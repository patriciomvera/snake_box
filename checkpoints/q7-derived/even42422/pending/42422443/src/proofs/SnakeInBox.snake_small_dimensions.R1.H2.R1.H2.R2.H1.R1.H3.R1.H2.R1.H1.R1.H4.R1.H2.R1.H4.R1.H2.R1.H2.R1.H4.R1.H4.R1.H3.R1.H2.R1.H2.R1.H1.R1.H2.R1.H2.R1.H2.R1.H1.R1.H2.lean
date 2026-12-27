import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s13379 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1099005865581412420) (lf 90117) (lf 90117)) (lf 125357547602052) (lf 3375481) (lf 94566053789740)) (node (lf 11745222791) (lf 7315693637) (lf 107214061633582) (lf 91262015537160)) (node (lf 1269903) (lf 70926084186161) (lf 7600878292670588829712) (lf 1044912086343614476)) (node (lf 130853629149326) (lf 3244301) (lf 774711497837576220) (lf 111056043720740))) (node (node (lf 7158066364012550996100) (lf 1941707) (lf 3408255) (lf 1080959575597465646)) (node (lf 1187982) (lf 16577781959) (lf 13087211604) (lf 1044928579017981960)) (node (lf 8486285992611741450374) (lf 16443662515) (lf 1080943083728535568) (lf 1044916484390027284)) (node (lf 1466419) (lf 3440925) (lf 95663551791132) (lf 1062942977795948586))) (node (node (lf 22541666230281) (lf 62127843434513) (lf 95668450738200) (lf 8053801044)) (node (lf 1220740) (lf 7315742795) (lf 79173158895632) (lf 1044943972181000200)) (node (lf 15570641062) (lf 1693423836756623464) (lf 819749693805658136) (lf 1098987170662236180)) (node (lf 12282388631) (lf 3244337) (lf 7600833269868454576168) (lf 134152364376112))) (node (node (lf 9887652997286160605194) (lf 778319) (lf 13086916636) (lf 765688905285599240)) (node (lf 12550627475) (lf 16175177901) (lf 8855193839290336739344) (lf 891789696731217932)) (node (lf 26941055082509) (lf 208915800236140) (lf 1080963973643681816) (lf 1062942977795899428)) (node (lf 102816351084699) (lf 3293515) (lf 1080956277868068904) (lf 134155988697136)))) (node (node (node (node (lf 1138821) (lf 1098993771087544390) (lf 1138821) (lf 1138821)) (lf 4765294601) (lf 3473785) (lf 94566322470956)) (node (lf 26939175854093) (lf 16443580645) (lf 107214598209590) (lf 108856349065224)) (node (lf 2214830097) (lf 111225898279995991999184976) (lf 819734305072136208) (lf 8707664920497642422284)) (node (lf 26941189365777) (lf 3408145) (lf 92367030124572) (lf 16375218212))) (node (node (lf 1409392645) (lf 15906414733) (lf 89619861569552) (lf 927841586850152502)) (node (lf 12013723795) (lf 8121098345) (lf 13087244408) (lf 111055640854536)) (node (lf 26940786663461) (lf 9224480056519836713138) (lf 95660598853656) (lf 8707628896098669903892)) (node (lf 837769598262853778) (lf 3408159) (lf 100061195714588) (lf 8560172049193664806954))) (node (node (lf 1138699) (lf 133055068520594) (lf 13086916632) (lf 131949717815408)) (node (lf 1237139) (lf 16846266603) (lf 819734300642738192) (lf 127550328799240)) (node (lf 102815948431499) (lf 1693423836756623464) (lf 1080958476085461016) (lf 134150351355924)) (node (lf 1107986125593821334) (lf 3359031) (lf 774711502937882664) (lf 1062957271447273520))) (node (node (lf 11611021453) (lf 1990885) (lf 774711505823563816) (lf 909804095508938760)) (node (lf 1279039888305635340) (lf 7584210991) (lf 6715389541134645952528) (lf 134149814124556)) (node (lf 11611234445) (lf 974959) (lf 102260621656088) (lf 5369102372)) (node (lf 1523884) (lf 3318163) (lf 783720901215895596) (lf 134152364621874)))) (node (node (node (node (lf 1138823) (lf 134154512121936) (lf 1138823) (lf 1138823)) (lf 7047094341) (lf 3375485) (lf 819750797746552878)) (node (lf 44533509398541) (lf 16443547845) (lf 927848738104918074) (lf 16374857736)) (node (lf 1368227) (lf 132507124990184) (lf 837748703850086416) (lf 1098987170125365260)) (node (lf 62125695688721) (lf 3375385) (lf 94563637493788) (lf 91264834207782))) (node (node (lf 10000375941) (lf 61028197556295) (lf 878296495001272336) (lf 1080963973643976758)) (node (lf 46731190542357) (lf 132506789404841) (lf 783705503086870544) (lf 16374956040)) (node (lf 57727649128487) (lf 16443654372) (lf 8321728536) (lf 81369229557780)) (node (lf 3422855189) (lf 3227941) (lf 102262634922012) (lf 8707755008982864412714))) (node (node (lf 9597722763) (lf 1728711) (lf 13087244312) (lf 134150351478804)) (node (lf 1261025489527685140) (lf 1941613) (lf 79170877227024) (lf 134155988697096)) (node (lf 8633913991695749628042) (lf 8255135803) (lf 837765192095219736) (lf 91262686642212)) (node (lf 11585104751532957909034) (lf 3359035) (lf 8855220874082240544808) (lf 1062958370958917680))) (node (node (lf 5301739535) (lf 1990887) (lf 783720904101576748) (lf 134149813927944)) (node (lf 270359) (lf 16175194319) (lf 774698308798349328) (lf 7305676342096147333132)) (node (lf 26941189349415) (lf 2056431) (lf 6040485912) (lf 891820483057057828)) (node (lf 565315) (lf 3244397) (lf 8855256905078282829868) (lf 8560181070686570725444)))) (node (node (node (node (lf 1335435) (lf 1099008067020619880) (lf 1335435) (lf 1335435)) (lf 12175328513094792527882) (lf 3506557) (lf 927837189072076846)) (node (lf 82209907429036952849072136) (lf 15638257863) (lf 113262784872526) (lf 93461709930504)) (node (lf 88255274378863047984037892) (lf 16175169768) (lf 1080943082923048976) (lf 134149814485004)) (node (lf 62125695639569) (lf 3490073) (lf 94566321848348) (lf 882798990016774186))) (node (node (lf 13355835527) (lf 130855776895118) (lf 1080971122617221136) (lf 102262635135034)) (node (lf 10000416900) (lf 1080992019110461608) (lf 79170474541072) (lf 1044942872669356040)) (node (lf 57727112224777) (lf 8121147495) (lf 1080956277062172696) (lf 882786896194338836)) (node (lf 11437260579116744491030) (lf 3522857) (lf 8053800988) (lf 134151827750954))) (node (node (lf 11476885643) (lf 16577519767) (lf 95668450738204) (lf 134155988697183)) (node (lf 1269787) (lf 13429734148749317144620) (lf 6346436645261274316816) (lf 1098959682334261260)) (node (lf 59926672416811) (lf 1711438235534573676) (lf 95665565057048) (lf 882798990016725028)) (node (lf 12550824091) (lf 3350935) (lf 1080956277062533160) (lf 129749620490288))) (node (node (lf 9731956871) (lf 1990851) (lf 837765199141748782) (lf 81369229328392)) (node (lf 188431) (lf 16040714415) (lf 8855220860888101011472) (lf 1098971776962347020)) (node (lf 131403384971431) (lf 8658067569) (lf 8322236440) (lf 108857020432420)) (node (lf 1663171) (lf 3441009) (lf 1080958476085788716) (lf 1044942872669454404))))) (node (node (node (node (node (lf 286725) (lf 1044943972181082182) (lf 286725) (lf 286725)) (lf 1035941177349128326) (lf 3408249) (lf 94566322225196)) (node (lf 13892968591) (lf 7315693605) (lf 95668451377198) (lf 93461307228168)) (node (lf 1237135) (lf 62129722499121) (lf 819734302656217104) (lf 1062926485121531916)) (node (lf 130853629116558) (lf 3293453) (lf 783718697226534940) (lf 134153975185444))) (node (node (lf 872488965) (lf 1663117) (lf 3441023) (lf 1080959576134516782)) (node (lf 1187980) (lf 16577781927) (lf 13087244372) (lf 1062942977795899400)) (node (lf 8486322021408760414342) (lf 16577880243) (lf 79173159682064) (lf 1062930883167944724)) (node (lf 3959873587) (lf 3490077) (lf 1080959575597105180) (lf 134151827488810))) (node (node (lf 1677860873) (lf 7583965201) (lf 100066497314840) (lf 8322236500)) (node (lf 1237015) (lf 7315742763) (lf 756683904920027152) (lf 1062958370958917640)) (node (lf 90068884532267570048622626) (lf 1693423836756623464) (lf 927836086473162776) (lf 1098989369685524500)) (node (lf 16577388723) (lf 3391797) (lf 774711500521963560) (lf 891820483057057840))) (node (node (lf 9887652997286160605188) (lf 106994141370981130044981282) (lf 131954482479132) (lf 76969035268104)) (node (lf 102264984453258) (lf 1080994218402152620) (lf 756683910288834576) (lf 76971182948364)) (node (lf 59926672416805) (lf 1056887) (lf 100063611633688) (lf 134151827439652)) (node (lf 138001260109979) (lf 3424597) (lf 6715398563727063498796) (lf 134156257165360)))) (node (node (node (node (lf 1204357) (lf 8707908146763358076998) (lf 1204357) (lf 1204357)) (lf 7047094343) (lf 3506553) (lf 7600878309163263246382)) (node (lf 26939175854089) (lf 15638241477) (lf 1080963977066709046) (lf 5369004040)) (node (lf 2214797329) (lf 111225898279995991999184944) (lf 819734305340571664) (lf 882782498147827724)) (node (lf 62125695688749) (lf 3440913) (lf 783720896249823260) (lf 1062977062656868388))) (node (node (lf 2483134469) (lf 1941645) (lf 107212047613968) (lf 100061598613558)) (node (lf 12013756563) (lf 66528037642281) (lf 79166716444688) (lf 5369102344)) (node (lf 22542605918217) (lf 16443654372) (lf 5637373976) (lf 1098971777499217940)) (node (lf 1089973376620322978) (lf 3440927) (lf 1080963973643681820) (lf 8707746001783609655338))) (node (node (lf 2885787659) (lf 46734814781461) (lf 10939727896) (lf 16375341064)) (node (lf 12282159239) (lf 15906726059) (lf 837748699420655632) (lf 129749620490248)) (node (lf 8633913991695816810658) (lf 206716776947816) (lf 94566053412888) (lf 8707908119275567382548)) (node (lf 1499305) (lf 3408183) (lf 774711503206318120) (lf 134153572483120))) (node (node (lf 774698310208405636) (lf 1876163) (lf 878296496611885096) (lf 76971182751752)) (node (lf 1279038238836817932) (lf 7449731119) (lf 7600833256674315042832) (lf 8707610877302113878028)) (node (lf 130303739125901) (lf 974943) (lf 1080966172666970136) (lf 127550328537124)) (node (lf 516155) (lf 3514795) (lf 783720901484331052) (lf 1099005864373452850)))) (node (node (node (node (lf 1204359) (lf 1062977062656868432) (lf 1204359) (lf 1204359)) (lf 5436383241) (lf 3391869) (lf 819750798014988334)) (node (lf 44533509398537) (lf 1099008067021611204) (lf 107214866694202) (lf 91262686642184)) (node (lf 1400995) (lf 132507124990184) (lf 927820696129224720) (lf 909804095912099852)) (node (lf 26941055115281) (lf 3408153) (lf 94564040146972) (lf 1044926379994775590))) (node (node (lf 13221601413) (lf 131405532717255) (lf 819744752043212816) (lf 1080963974181027894)) (node (lf 5704458261) (lf 132506789388457) (lf 819734300642705424) (lf 134152364376072)) (node (lf 57727112241161) (lf 16443654372) (lf 774711497837576216) (lf 1044916484390125588)) (node (lf 20669939732) (lf 3309861) (lf 131948912214044) (lf 909820588586516522))) (node (node (lf 10403029131) (lf 1728663) (lf 107213658325020) (lf 16375341092)) (node (lf 1261021641035644936) (lf 68727060930667) (lf 1080943082922541072) (lf 666609713080860684)) (node (lf 1417261) (lf 16846315707) (lf 95663149137944) (lf 91264834125860)) (node (lf 11585104751532957909018) (lf 3391803) (lf 783718702192640040) (lf 134153706717232))) (node (node (lf 3154239499) (lf 1892515) (lf 1080958479508570156) (lf 81366276538376)) (node (lf 221207) (lf 16175194287) (lf 774698309066784784) (lf 765688907835981836)) (node (lf 91277957943850287122169870) (lf 2023663) (lf 131948912214040) (lf 107757508788260)) (node (lf 614467) (lf 3342701) (lf 819749698234925100) (lf 8707755023276515573828)))) (node (node (node (lf 1597579) (lf 1053955576127045770) (lf 3539325) (lf 1080959575597416494)) (node (lf 9731948684) (lf 15638257831) (lf 113262784905294) (lf 882798990016725000)) (node (lf 1368103) (lf 16577896691) (lf 79172891000848) (lf 8707908114877520871436)) (node (lf 11215841098488869093392) (lf 3522841) (lf 819750793317302300) (lf 891806189405732906))) (node (node (lf 11208417415) (lf 1071970524325265550) (lf 89619862323216) (lf 1080966173204283450)) (node (lf 1220754) (lf 128108541542568) (lf 79170877194256) (lf 1062957271447273480)) (node (lf 57727649128457) (lf 8121147447) (lf 92367030124568) (lf 8560172037099036901396)) (node (lf 11437512784544503578646) (lf 3162411) (lf 131949449314332) (lf 8707908131370195288106))) (node (node (lf 1155085) (lf 135254024700054) (lf 107214061027356) (lf 134156257165407)) (node (lf 3959660571) (lf 16175177963) (lf 6420223621556246741008) (lf 765688905285795852)) (node (lf 24741897609229) (lf 208915800236154) (lf 95665833492504) (lf 891806189405683748)) (node (lf 16845856947) (lf 3547567) (lf 92367030485032) (lf 16375218224))) (node (node (lf 11745239183) (lf 1990819) (lf 107214061338670) (lf 1044916484389896200)) (node (lf 778263) (lf 8855513644349823500462) (lf 783705508053106704) (lf 891789696731316236)) (node (lf 131403384971407) (lf 8658034801) (lf 131949449314328) (lf 1044943972181000228)) (node (lf 1728707) (lf 3482023) (lf 94566053740588) (lf 1062957271447371844))))) (node (node (node (node (node (lf 548869) (lf 1062958370958999622) (lf 548869) (lf 548869)) (lf 5436399685) (lf 3424633) (lf 1080958476622889004)) (node (lf 7600842263877932630150) (lf 6778560549) (lf 878304194132918326) (lf 3221520392)) (node (lf 10335993998) (lf 62129454063665) (lf 819734303058870288) (lf 134149814222860)) (node (lf 1071952929991475342) (lf 3326221) (lf 92364614205468) (lf 127550328799268))) (node (node (lf 1409359877) (lf 1941701) (lf 3506559) (lf 1080959576402952238)) (node (lf 10134659219) (lf 15503777959) (lf 13087211610) (lf 107756703318024)) (node (lf 8486322024707295297670) (lf 16846315699) (lf 92361661317144) (lf 134150350995476)) (node (lf 133603213631667) (lf 3522845) (lf 95665565057052) (lf 7305793452179133595690))) (node (node (lf 2751602697) (lf 1728595) (lf 107214866432024) (lf 131949449314388)) (node (lf 3691192343) (lf 7181262891) (lf 774698303697944592) (lf 134153706717192)) (node (lf 90068884478223274941366282) (lf 206716776947830) (lf 94563637493784) (lf 1044916484390387732)) (node (lf 12282290327) (lf 3424565) (lf 774711500924616744) (lf 107757508788272))) (node (node (lf 9731940491) (lf 1892581) (lf 13087211548) (lf 882782497342062600)) (node (lf 10477894764999764770828) (lf 1957999) (lf 756683910557270032) (lf 1044912086343516172)) (node (lf 59926672416781) (lf 1007735) (lf 100063880069144) (lf 107756703318052)) (node (lf 1126002723126591642) (lf 3539285) (lf 783720898799976492) (lf 1098986073163857970)))) (node (node (node (node (lf 1335429) (lf 1044946171204337738) (lf 1335429) (lf 1335429)) (lf 5436399625) (lf 3539321) (lf 819750795733286958)) (node (lf 26939175837705) (lf 16443613413) (lf 107214598504502) (lf 127550328438792)) (node (lf 303139) (lf 111225898279995991730552880) (lf 837748701165731856) (lf 8707745985290935238668)) (node (lf 26941189333009) (lf 3457297) (lf 819749693805658140) (lf 134155988697124))) (node (node (lf 2483200005) (lf 129755929673868) (lf 756694357259911184) (lf 100063611879478)) (node (lf 14161436819) (lf 7584161833) (lf 756683904919994384) (lf 127550328537096)) (node (lf 57727112241189) (lf 16443654372) (lf 131948911755288) (lf 801722100888240148)) (node (lf 1089973376418857106) (lf 3490079) (lf 100063611633692) (lf 891806190077001770))) (node (node (lf 5033271307) (lf 186922681647124) (lf 13087211544) (lf 134149814607884)) (node (lf 1499287) (lf 16040943787) (lf 927820693310242832) (lf 16375218184)) (node (lf 8633859947400709554314) (lf 8389615707) (lf 94566321848344) (lf 1099005862360186900)) (node (lf 1491112) (lf 3424567) (lf 7600842277067709333544) (lf 909835981346619440))) (node (node (lf 1171471) (lf 1876131) (lf 1080956280485314600) (lf 1044912086343319560)) (node (lf 1279039888305586188) (lf 16175194347) (lf 774698306382430224) (lf 765688905688498188)) (node (lf 129753983303820) (lf 115457138689183988937637950) (lf 102262634922008) (lf 129749620228132)) (node (lf 516151) (lf 3309923) (lf 7600878308063751618604) (lf 1099008063396741170)))) (node (node (node (node (lf 1335431) (lf 134155988697168) (lf 1335431) (lf 1335431)) (lf 7046995977) (lf 3416479) (lf 837765196256067630)) (node (lf 44533509529617) (lf 16040927463) (lf 107214866972730) (lf 91264834125832)) (node (lf 1466531) (lf 16175186156) (lf 927820696397660176) (lf 1044912086343876620)) (node (lf 62125695672361) (lf 3424537) (lf 1080958476085461020) (lf 1062940778772955174))) (node (node (lf 13221666949) (lf 130855776895174) (lf 878304191582781456) (lf 1080963974449463350)) (node (lf 5704491029) (lf 131957033582820) (lf 837748699420622864) (lf 891820483057057800)) (node (lf 26940786647049) (lf 2007268) (lf 783718697226534936) (lf 134150351093780)) (node (lf 20669825044) (lf 3326245) (lf 8053751836) (lf 1044928579018293290))) (node (node (lf 11476770955) (lf 1630359) (lf 94560953065500) (lf 134153572704324)) (node (lf 1261025489527685128) (lf 68727060930661) (lf 79172890492944) (lf 666609716033650700)) (node (lf 26941055131685) (lf 138004951548090) (lf 95663551791128) (lf 1044926379994693668)) (node (lf 11585104751532957843482) (lf 3440955) (lf 783718702461075496) (lf 111056043720752))) (node (node (lf 5301985295) (lf 1990891) (lf 1080971124496269356) (lf 81367081844744)) (node (lf 221199) (lf 16040943791) (lf 6715398548333900709904) (lf 8560054939110678544396)) (node (lf 91277957943850287122137102) (lf 16779231470) (lf 8053751832) (lf 1044942872669356068)) (node (lf 1614019) (lf 3375473) (lf 819749698503360556) (lf 1098987173883461700)))) (node (node (node (lf 1335443) (lf 1663173) (lf 3359103) (lf 95665565368366)) (node (lf 9731948684) (lf 16040911047) (lf 13086965844) (lf 891806189405683720)) (node (lf 96218610196615) (lf 16846332147) (lf 79173159436304) (lf 1099008060846604300)) (node (lf 11216124826914795126824) (lf 3375389) (lf 927837185984806940) (lf 93463857463338))) (node (node (lf 13355901063) (lf 7583965263) (lf 107212048400400) (lf 1080966173472718906)) (node (lf 10000416900) (lf 131957033582760) (lf 1080943082922508304) (lf 134153572483080)) (node (lf 10920940892388331929608) (lf 2023667) (lf 92367298560024) (lf 8707745989688981749780)) (node (lf 11437512784544503480342) (lf 3359023) (lf 131949717749788) (lf 1099008062859870250))) (node (node (lf 24740957921293) (lf 12765696389844702937114) (lf 107214597963804) (lf 666609712007053320)) (node (lf 6107144219) (lf 16175177957) (lf 7600815242275805528080) (lf 76969035464716)) (node (lf 59926403964965) (lf 1711438235534573676) (lf 927841584031383576) (lf 93463857414180)) (node (lf 12550758555) (lf 3293509) (lf 92367298920488) (lf 134154512121904))) (node (node (lf 13892722831) (lf 8929278100447367282850) (lf 95668451098670) (lf 1062930883167813640)) (node (lf 86441664369572614215221262) (lf 1974385) (lf 783705508321542160) (lf 909804095509233676)) (node (lf 96218677297294) (lf 3318163) (lf 131949717749784) (lf 1062958370958917668)) (node (lf 1613893) (lf 3539313) (lf 94566322176044) (lf 134153572581444))))) (node (node (node (node (node (lf 1106053) (lf 134153706799174) (lf 1106053) (lf 1106053)) (lf 7047012421) (lf 3449251) (lf 1080958476891324460)) (node (lf 1187857) (lf 15906709733) (lf 927848737836482614) (lf 107756703219720)) (node (lf 2214830105) (lf 70926083956785) (lf 8855256889685120040976) (lf 801717704855011340)) (node (lf 26941189365801) (lf 3375377) (lf 1080956277062172700) (lf 129749620490276))) (node (node (lf 2483101701) (lf 1613965) (lf 107212047581200) (lf 95665834098734)) (node (lf 10403094675) (lf 1908841) (lf 131954482544752) (lf 108856349163528)) (node (lf 1384489) (lf 16309182643) (lf 94560953008152) (lf 1098969578475929620)) (node (lf 133603213598867) (lf 3359007) (lf 95665833492508) (lf 882798990822244394))) (node (node (lf 2751668233) (lf 16309182611) (lf 113262784528408) (lf 131949449314394)) (node (lf 12282159251) (lf 16040960235) (lf 783705503086903312) (lf 111056043720712)) (node (lf 90068884532266470469812234) (lf 206716307161192) (lf 94564040146968) (lf 1062930883168305172)) (node (lf 16577388711) (lf 3522869) (lf 8855211866882985787432) (lf 1044942872669356080))) (node (node (lf 9731940485) (lf 1925349) (lf 13087244316) (lf 891789696731021320)) (node (lf 1279039888305635348) (lf 7584211023) (lf 6420241635954756255760) (lf 1062926485121433612)) (node (lf 59926403915789) (lf 1007711) (lf 102260219002904) (lf 108856349163556)) (node (lf 1532077) (lf 3490139) (lf 8855220876281263800364) (lf 1098987172675502130)))) (node (node (node (node (lf 1597573) (lf 134153975234634) (lf 1597573) (lf 1597573)) (lf 7047012361) (lf 3187075) (lf 8855256906177794457646)) (node (lf 44531361882121) (lf 15906676933) (lf 107214598537270) (lf 129749620129800)) (node (lf 352291) (lf 132507192107241) (lf 837748703581650960) (lf 1098986070613721100)) (node (lf 62125695688745) (lf 3522833) (lf 927836086473162780) (lf 134156257165348))) (node (node (lf 4630814725) (lf 44535523139655) (lf 774708755769425936) (lf 100063880314934)) (node (lf 1946361877) (lf 8121032745) (lf 774698303697911824) (lf 129749620228104)) (node (lf 26940786663433) (lf 2007282) (lf 8053293080) (lf 882786895388868628)) (node (lf 8929061901273685835922) (lf 3178789) (lf 1080966172666970140) (lf 8560181056392919564330))) (node (node (lf 5033517067) (lf 186922681532436) (lf 10939760664) (lf 134150351216660)) (node (lf 10330320810210796666888) (lf 16846250155) (lf 79170474573840) (lf 1062977062656868360)) (node (lf 8633913990596238000266) (lf 8389615675) (lf 819750793317302296) (lf 1099008061383475220)) (node (lf 1531963) (lf 3506487) (lf 783718699776720936) (lf 108857020432432))) (node (node (lf 3154255887) (lf 1925351) (lf 107213659013160) (lf 1062926485121237000)) (node (lf 270363) (lf 16175194343) (lf 8855211853688846254096) (lf 7231889365801174908940)) (node (lf 1433647) (lf 2056439) (lf 102262903357464) (lf 16374956068)) (node (lf 516143) (lf 3178861) (lf 819749695819005996) (lf 891820483728162884)))) (node (node (node (node (lf 1204363) (lf 134156257165392) (lf 1204363) (lf 1204363)) (lf 7047094281) (lf 3441021) (lf 837765196524503086)) (node (lf 82209907356971112272592904) (lf 16577798375) (lf 113262784577614) (lf 1044926379994693640)) (node (lf 3020234789) (lf 16175186152) (lf 79172890951696) (lf 1062926485121794060)) (node (lf 62125695672337) (lf 3473689) (lf 94566053412892) (lf 134151559315494))) (node (node (lf 11208351879) (lf 113813011087502) (lf 107212048072720) (lf 1080966172667183162)) (node (lf 10000416900) (lf 1080992019110461608) (lf 927820693310210064) (lf 107757508788232)) (node (lf 57727649128485) (lf 8121147507) (lf 92364614205464) (lf 7453367392674450538516)) (node (lf 1499191) (lf 3457321) (lf 8322187292) (lf 1062942977796210730))) (node (node (lf 11476787339) (lf 2023575) (lf 94562496643100) (lf 134153975357514)) (node (lf 1261025489527668744) (lf 68727060930605) (lf 79173158928400) (lf 8707529812508821061644)) (node (lf 26941055131661) (lf 1711438235534573676) (lf 1080959575597105176) (lf 93461709930532)) (node (lf 12550824107) (lf 3506491) (lf 92365017219112) (lf 127550328799280))) (node (node (lf 9731956875) (lf 1925315) (lf 819750800632234030) (lf 882786895388639240)) (node (lf 778267) (lf 16040911023) (lf 783705506039840784) (lf 8707628891700623392780)) (node (lf 96218744414351) (lf 8658067577) (lf 8322187288) (lf 134153572483108)) (node (lf 1630403) (lf 3408241) (lf 94564040474668) (lf 1098989372906750020)))) (node (node (node (lf 1597587) (lf 13624713357) (lf 3383707) (lf 95665833803822)) (node (lf 9731948684) (lf 16040911015) (lf 131954482479188) (lf 93463857414152)) (node (lf 100617059360903) (lf 16443662547) (lf 1080943083460100112) (lf 765693303332306964)) (node (lf 11216124826914660876304) (lf 3391773) (lf 95663149137948) (lf 1044928579018031146))) (node (node (lf 13356032135) (lf 5436465169) (lf 13086457880) (lf 113258019848270)) (node (lf 10000416900) (lf 131957033566376) (lf 79172890460176) (lf 108857020432392)) (node (lf 15637749927) (lf 2023607) (lf 783720896249823256) (lf 1098986071150592020)) (node (lf 12282388647) (lf 3178801) (lf 6420241649148895789096) (lf 97861903990832))) (node (node (lf 9887652990688889487364) (lf 778331) (lf 113262784528412) (lf 76968229961736)) (node (lf 6107389979) (lf 132507057823917) (lf 756683908275568656) (lf 882782497342259212)) (node (lf 59926403964941) (lf 208915598884972) (lf 100061195714584) (lf 1044928579017981988)) (node (lf 16845856939) (lf 3162443) (lf 1080956277599633448) (lf 1062977062656868400))) (node (node (lf 11745222795) (lf 1876069) (lf 95668451344430) (lf 134150350864392)) (node (lf 1269911) (lf 62129722695729) (lf 6863008529720864587792) (lf 76971183046668)) (node (lf 130853629149350) (lf 3178765) (lf 8322482200) (lf 134153706717220)) (node (lf 11953940565910645915652) (lf 3252619) (lf 1080958476085837868) (lf 8707908145663846449220))))))
set_option maxRecDepth 524288 in
private def p13379 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21b20f8c02f03e119961e981d2809b013402f41bf809a0b040f94123837e048a190c33f0641107601580270cc903f607e841c90ab0b0c16c41f183e200b2429c017035107c60f883b29073059c016470190520b62323c82301a1190613a832c87bb012c02f42c5858a07ca07ec26100ea03f21c0c2a5007e04920f8c3dd03e100d601a8852864b0e041d8424784e2080c1234323822604440bf4247848e096a03bc3250645008603b8079004118ee06d834f03a50eae062833b03790e761ce816702ca1daa1cec70102c61b92198c78b0fbe058438d4321819a096a15fc04310c50af602a82cb029907ae0a6805700aa027a08fc3210661033e15e8265057d022e040811f0305022606d81eb0212022c0728089011a0eac1ca80ce81170e841ce8395074e022c06741b585f206d231cc2cf029d18b6057810701cd16e61cc83ce8b63216407643d787ae039a06fc1a301bd16b608b876e8a2f06640cb85c8849f1abc10487d0836b020c0c1410d821a16ec26a832f0b720d3441c8417078a16d429780bb01661cd40d98199032e16242cb81cb03ce16b40d185b0821b043428f8517016a146c1278107097d04360da810c849f03741a6824e8827004c05b4411882603921aec3a301cd06d6121835d03ce0cbc05d862d0c8217ec1a681b486bb090c19780bb0c5a19041ae86390e610d760cc835d082118b605a874886bb176c1ae81cb0c5918e6057857488230cbc435863886bb0d3c1bc81a301be0f44208835a836b017416b8379021206d41ae80dd083219041d180b501d906d61bc810905ae01740da43e3883603a21ebc3a307ad093e073841b107106d642a80e8821b042412781e70c0a0cbc323864501ba0d3405a883307420e8c1e28419036a0d7c0ae8163021a21a43d1424f821218ec12783e290db0ea407343e3865e21ac322424f81b6191405a883307420e541f1824f0af6084c06b486b816a02ec3a448698e6a00c43ab4867806201aa1fec08307f9219608080a083ab036c0ea4863818a03521c2c38507e5218619e837486470c8c1ba41d5869e0752379c1610de5217e0be818305ea053a42ec2e10631216e37186f302aa1bfa070c35301c1069e03c80a081c303840d381e490b30e841ca80d087530e7c1d4485780d2028a10dc21b045921561ae841b874a106a417c07d01411096416822b1055108e14d8120813b040404e425d869a0972210c0b101cd101e03d8406883f0a2415d441581ba035c0738413873e0e4a1c7c38f0131101e179818087fb0be40c043fb85160a6415d43b987720ff2099c1330ed50fae037809887d30a1c15b438f871e0ff21f3c07101310f6e179817e84330f440e9417583de05d20ffc2c5105d05ce0f781728287043c0a14145821e05120dec1ed037907ce0f98218837307b40dc41d183d607420f8c1f103fd097612f825c878f0f6c1e343b987b60ee21cdc3db07350e3e1ed838e81fb0fac07e43a387d60e8a1ecc3eb07cd0e661f58398876b0f641da438587b20e121c1c3e907050ede1fd83b687c7101c1f143c5880e0f121ffc41508250f4e20a83d2878710541e143ad883e0eb21d3c41f074d0f4620f83d08793107c1e443c187fe0f021c0c3ff07010db6210836c883b10941b643ed88460db21d6c41d06d9098e1f6826281fb0eb407e43ab875603f21d3c3a701f9074e0f581d283ab07ac0ea4147858a051a06fc1eb01bd214e1458200829b044c0a6414b8226052a10dc1f90435048e0888122824b0444092414f8226053a0d4c115035106be08a81ae835704540d541ad822a06b20a8c11302a1080e0fb8202849307ec12440a78222029a428c2890659213e1798316909b028401b8120872b101c1ca43a9875203f2425c27106590f3620383cc909300dc082484780f6207a422c28705750e961ed83a490870a6c15d484185de0bb413e4405880e10123eec7cb0e6a092c3ee42a385460a7c1ba483f83ee0a6410147f78fea1fdc11787fc82eb01bc0ba483d86ee0d6a41dc2f705ea09f241cc37906b5051e087804f028d0f761f483dc906f0a34196435584de09c41aa483584ce09a41aa43e1854a0f82419c0b501cd08e603e82389063104c20a83f6905f013c0a241bb83da06ea1dec41f07790e7e20a839e8f2301ec05046f78ed21e4409586aa8243044409043e182221bda1a8c08307c1037e1a880df03a520b603d809a90570bcc18a482987e20ec2413c2c105b1103e0ee810487e30ffc1f843df861e0dd21bfc3df081e0dfa412c34910470e641f5840a90430bc418a481f85e6060a060c1ed018a0cec0de83490792107c20040bb8182002c05d481d903a058c0b0866e903b197c0b2868e8eaf015403540a7853604fc0e2803b0245029605380a502090f8617c8238800b0014000875687770f841dd43f586da0c3420e841f07e9206e20783de8f43103c1dd40038006000416181448edb01ac00b80b68eaf0b0410c43e1881e0fba1c6c28905161dda1bec37d07c108060fa820081970fec1c640c78196031c01046f7807e048a19ac3d1083e1042197c33504d20cba376c6730dda059c3d0467382c605840aa86f68cbb1b743b6815f0ead04663c7876f02ca1ba2086c16702c61c12016c10d023100a601b803b0209008e014802d0046009c369402d805219cc015865c80530094014802d0cbd) (ReplayFast.packedGroup 6 0x9c336402f81de0184017816302aa099c018832f0f7900be01784ef0587152402181cb0be20354302402f873a0bfc180830302c6099c017886d02860a2443f87b905fe0c040b181cb0bc60b0c25784e702e20302161c30302c62244366414382821b240e5811b112201fe2f1887f018212ba017c39d05fe0c0c0b1812704ce09fc17c833105120a2c20e802f005a0ebc3d08143058601fc192886f10ce075c3f44325912e0c92161c2f902f2047435b832482870a240b7830302c609a41618143039e072c0d580310fd1107614582890ff90cc617c816f024e05043648179023a009c3da86b7005a0ebc3d0810f066220321cec39d02aa099c375886d0d461edc109830508391bae1ce815504ce1bac14487948dd705040bc87b7060a1eea33ec6cf0ffe0824405439d84ce099433e82fb10da0e74153828910fe0dec0e5813f0bc61bac12184af09ce03040b8879580621ef2375c6cb0f2a1edc448817109cd0e76132814103960e74092467d85f21bac145813f09d6095433e86ca8dd70be40a0811d0d6e1ace113820a80070b0c16c83ef07e61e841da8003005919f63fd8209100913ae121823d09d50c963d387ad04121a7a015c1b10dad00060158001064a00b220ec7bb05161eaa1d0c67f03621aca077c883083903ae1a180eb01de03b21a1c37907420e8c2028419107a0d841b28342883b018433e87ed025222640b1867302c21074375489991321fb409a81370b2a1524057860501ae0d8c0698823068d226e05980d691331fb40ca81370eda04d444680af0a2e0dec06bc34b08160e64069c0d701e2034a43dc16302c20afc18287168fdb0cbc3f6483981e6039a3f6c71d0b8e1db429980af01761fb238ec16302c21c723f6c74f05fe033c3a6467d80c200c433e8137026a1fb4144887b022e165441c854890f70a2409a8137006206543b6888d107302bc33d47ed8cfa04d40188839022e16543f68548907319f409a81950eda00c444687ed815e19fa33ec0310fda0a2414888390b8e058c2c38539015e19f43a548398fda0a24018887b032e12b441c876c90f71fb4018888d0eda0a2441cc0af081d1fb6018826710721fb42e348398062099c43d87ed82c605543dec74f03621ef441c87ec90f71db42f382f910f62234057874886870bfc1a1487b89b209042e0476d8eda065443d476d8986065c2c045e78ba21db42e384ef031a179a44bc26704ca0bec101808102f9200e149803f1005222e154881890bf188c0c4851e904b138c0cb85de8db7131c05784b0871b1b6c1c645d18ba2065c0c5819509b51d863c381650dc51a0610786e0852700fc09041318d0204c4346406185260182390c72105fe1c8a373c33b104a0af21c6c76102ae1b9a03fc07f11150a4e13382930516033c09f885f05120e34109869090bf1e1c3bc81650dc621b442f87468db705940ac86da85270cbc149822702311de63c381590eb91d1e34587790ee51a3e34781590ebe1d7410b86828c931b1436882070d79043608686488ba31744270818709f117460c481930ba1103625e81890aad0f161e283a0878f0f1c206440f912e1d1a12ac2f904aa1adc0088081081d225e18283030e951d1e3a382ff0e892256059874d05fe1d3a40cc2d710310356062878f01aa041c2ca478f86760e64205860707570ddc1a2406180c20eac144854911061e3c27743cf8dc6023434543ab912a072c0a085490c0a17c408d83ab079e0e6415e888309dd225644186050b8e13bc15780450d19222602382af0d1920e60eb886e8edb20e40c7819909cd00c6018876c8efb14fc0c7853280c30184444877c9127064415e853e91230644021853e91130c0c144878890bf0be441f8011010200f4207c85f081e05f22dfc1710b7d20e626c81910b7d1e2e021888880c320e4030878a90730bfc41c478f80861a423bec2890f1d1a3e3c5877d0d1d223e25781910a7d178e2f1819109d11de610487789107099c132888290f30dec43c488d895e0664299488b80aa05f2444c04709b1145e28b84f0910f034407980e4910b0abc2e348838f222206050807d05f51fce10782150fe521fe27881910bd11cf638b808d0d95182608686088b63041c2d8467d8cfa085439e487d8166164243dc1990989018e19d834880c30c0c3c2400180c600040304879867621de184834910eb10141fc4839860a1e1a3fcc7f90b8d200e17c86b68efb083c3be441d84ce099420e47f9855217223f8c7fd042a1b3220ec179024200440a6439d806e00fc11b8331843e082a15fc39d06610af608582be82bf00ac41c404b82be012a0ffc02f0839043e08781fe82d705ac15e4145831a0624234404b80960b0c0a247ef852a0a5c1ba46c1867606ea35fc05500a2060235cc2290145091e1b9837106522102064c0130192091a35bc29d04051ad601c810484171ad410587f1041e1b02105c6b50d7e1adc10586b88d6b1ad43f887ef0d811ad635f86b48fdf1fc410b87ee8d831b043fc47f184261fc23f4c74903621fa23f3c7e703621d023f5c7eb03621d323f8c2150412200a360c217041a1fc235fc6c10d92081c35f46c184220814360487380fa04122dac52f016616d20d9c1a3036521c618b814105de0492437c055029d21b602a814c90d70b2c0a7486985960b8a1a0c34110c710141f6485981ba)) (q (ReplayFast.packedGroup 6 0xcec00482bc88e71e442394475818a0cec083846888e70bcc17b8001056a0be4275825503961824154837b08e6151429380bb016a1d12239c47309d213b4062846a88e7010c373889b0bdd11ae19d8469020e1312234c0b301e90e8608a81fb064e09f218fc3a101a90bd63bd82090ee909563c882f300020bdc15c82f504aa14043c5851706c60734190831f0da10d8e1548884869710742a280b50a4d0d1e1a58363068d0bd617982f505ee0004234842f033211cc23a883a885f10c4217827c88d311a4235883a8a0314042a445178a2e181220ac54b0ef107461e486c0832707440c9818709f507462e9818909c502ae055858081af13b40c685c2800300042f1854d03a2035c179855b030e105429e454d83a2035c2a6441585660c620a6c0570299074600082f301ae074419782670bc60c641598415030e137220ac5cb0bfa011c2cc84150c0513762ee80bb09b914ee059858483a3000417981d105660a2406b85eb0a7617522a5c1630bed14ee30f80bb0166045c39240d780020bcc13380d70a9619cc0c381d1054e0a2418782b30b8a14ea339c54b00020bcc06b8267065e0744153830f0b8a1562337c34d01ba18061ad841b01cd152e000832f01ae0bcc13381d1054e0c3c300854b01760c043a74601865e17122fbc7b702aa1e1a2e2c5410a97058c2e241198a9604622a0c3770a820d2a26ec0b3018221b426e41d183a200022e4c0a100f221c22e2c11902b2152e4368762871b02bc2c241bb879a06ea06bc001071a035c2a580d70b92011c2a3c5970bf6180420ac107016210521aec13702521a5a06bc0d7071a000206bc0010bc60c64153837706ba0d2c20183ff06b60d342a385f70b26011c05880d686bb0ddc29985810b86171408380b1069603741ae840a8cdb04ec09781350ea90e3615981d081f319cc1c640f58c8e0d12077c1cb068a0cec2594097812e02bc07a80f901dd198605780b30b3d074616e831883730f241e881b902e20742324c0b1018117363da82150f4d14d606681c8871302bc05d832f0e9103b617982f1031214d42e68043047e160c038809782160174057809707120e7c07645e385ba00022abc5d50312139213fc7b902e21e5a0ffc5c909e206342f440ab898a06342c540618aae061c29c40018002099c1328061015607fa030c06104fe152400082d1097a064c29c81cb0af6158419d857d0b670ddc1a2854188060ffc1b043258efa06540c5853484ff0004133826504fe15040cb818b000216cc03082d105ca12fc25882f9039612dc259823d06491506000826704ca09fc2d980610002152c16882e5095e090c0e583250a8116ce030800104ce09942d98195032e09fc25645b380c20004133826504fe2232280c88d032a065c25643dd87ba161a273c0af016616ca26ec72502c21b6220ec0af10f9104642f860487ef1d8c0ab86e887bb16540c984d28767145c0ca8824874304ec09a878c873b1fac3c642c38fd21e2206ac3a10d210186000828f050e0a3403082c3073a072c06a80ab06b202ec0578749075f1d34108873e81570004143839d051e02aa06ac4ef0c0a17c402180d4873b0b0c000828f050e09942f3825504150e0e2ef81930a3d0956401825486cb045c444435989a606242d143078c0a17c42ca80c50f1e041c183433182ae1b7a192c2a910f10c263358715042a1c2a030c2c300c2179c17c8001050e0a3416882e5064a06540cb882509ba0dec154823d061221d41a543258a2e1e2c15486d0860f02bc068423390fe062c0cb84fa823b178c0c5819709e901fe1a6886280c30004147828702820b0c03086090316065c03f84fa80c30dec1618001050e050408d81cb051e0a3416882e500c20aa408e818b032e13d417c8501047a08cc184836507ee142c1ff8358823b05042f184e905f2047402186b70c910c0605785b485f702cc060417981b605e20ffc1ff05f50b0e000826704ca09fe0ff82fb00f6027a119c37b10ed07fe03e809f8456027a0cdc19b027604dc345419d818a1b020cdc785026a1b220bcc0c5015e03ba0a1c7e70efd03be083841101a1030639581550e4902ae0a0807f823a0be435b820a80c30aa40604049842a083c3b8402f8d161dcc10a8784805702ac082400191060002004c8230689000603080ef005e099c02482f90002058c3398161029605340eb8009002e1c2405b802a80930184077802f04ce099417d804902c619cc0b0839c80bf00b41d883c10339012e33086f1041e1bd2024c06101de00bc000c00109de0b0c077400180920a2438e8000809321ec000c27f024e012c14581ff005a0ec41e0800106020c0c14482a700920be443f81cb0bc60cec1a4840b08020e641e48893095e031436081a101761fa2024c3030512049c133826505f605bc0cd8049011a1b32024c2890e31000613f804b051607fc093802d076601fc1d883c10706099c0a184eb01220be425783dd00be000402480af01760534394414384ce0994365873d0ff6066c104816f100a0bec119822c80ff0cc4337404b824e09fc0a0807f06060c0417f8325075e0ec43d083c10e2a050c0b781790336012c04686a080ff050408d81cb083a0c1418384eb0d9e1c6c17c808d00fd03061bd80c0883b1cf440982a909e10e7640e817902820a2c198c70d04261c5a192c02d02be) (q (ReplayFast.packedGroup 6 0x18c03a807900fe072c00082c70182156c04f854e818300041638009031615842be809f86760ddc004832f0756100c1ff836102b2058c3b182cd023101fe2bd818b0ab101e6000806300fe0bb40f5807880eb01d4119839a812f007c00e80e1108101d603a8301065e02ec176807f00c600240f580c080f307a405082ed05de0bc41b883730202040c03c811d03c901d603a82ed0012025c0c3807f00c607ac05d832f013e0bec2db409f86ee0cbc17681eb001200041b881e9018203441688361082e0f3407f809f0202079207fc1150342067417f81cb034a114c42040d186320a9c2e2407580fe018c17681eb05e2002404b818701760cbc06884dd0396041c0f786490c7e18bc321826100ea0314057885881a30cbc00481870c920344076c107015e051a068c5d7039603d43154097812e018c11985a3012e08cc0318625012e08cc031861b0466018c04b862306ee041c058866f0c41025e04b807f00c60004240847f10820bc41b9847f0902028c05080c900ce008204bc07f00c6000404b85a70b420ddc1a6835b082e10141d5833b0b36072c07f409780fe02ec197806305da07ac00480af018101fe0688097001206240c584bd05e212dc1308187095a12fc0f782e509820ddc0e584b306760eac03f84ba81a3018c04b85590a52156c25881090aa602d40a38554812f018c0048233012e064c20882f101da07bc0c4851300ea13540e58509018a098408380af01a2146c0e7839081db018c04b8009032613ec0e58611018a1694180805d0b61025e0048097031207bc07681cb06ca0bc41d685150a1601d426b80c50a2a098408380af01a20e441d380dd0a390eb6004809703120d9407681cb03de0ddc17882e5078a0cec07a83ab099a100413083ad069a13421e2c4c907870bfc08381470a090d9607681cb0012025c0c4823300c6148428380f506b103b600480970312061c03185570986041c057814709bd025e1198063001203b41b280970b4e131c2cd837702160cec06283b388d2167a04bc2f10766025c07ac0af020e03d204bc4fd012e18621d9c4f50c16025e11f8096871b184c0a3860c86cb189427c860f06ee042c19d80c508d2186a076c1cb00c600242e882ef00020aec1b280090ba203b426d4147869a03740a3409d80b60272182c71f02b21c8a07fc2ef05da116c22c81e904fa07ac42680fe8467018c004818b05fa000416382330c4e0b5c031861d065e02ec059874e8467018c1bd800105fa0b1c004818b065e02ec11981cb060a187c30984750b4d0c1616b8817060a1502119c009031606542e782330b050c1e1fc8405068d018e1798063071a018c05d83070a5e15d405a83b2860f018c00082f3058e095419780bb00120c1c1e180b5111614c21e1c88b0aed0c1e15483068367036c05a81b3078a03921c6c001058e14b40048573016a0e32077c0b503660f1c07743bf816a1d3a031c063077e0bcc2dd80af00020024163838c877f018c18080bb07670bcc00082c704aa103a031c2f300c60e6a04bc04300ba025a1d2c37708e90e860b181610dad0e6e00082c70012139c1c6c0bb065e0e0e39281630e9d0c1e004874b02c61c8217fc0af016616a2031c00105e60b1c17f825500120aa41bd80bb065e225440c85b70c5e031403181070a010bfe0e5800105e6002416382f304aa065405d832f112a0e3417f41d1818a074418384cb099e1b0405983cb078606ca183c1d10346132a0e8c107018a0cec057846901a214341c881a303a109360b181550e5109163b683dc83ff0ecc1c141458456028a08ec6b70742096a043c695026a1d4a004c087028a04742a4832f0a4e1514004853f017602d40ff4145810e149c08e85490a8a0bc42a184af017602d41978144839f03741d34087810e17ec2cb80b1023a181400485e90176073c19781ff80120bb40f582ef0e5605c41228727039604fc2e441cf8bf602c40ff84f1039617cc06285b1011a151a0a3c0e7083620f2055c6b704b5021e18382ef05da047400480bb083a0cbc0f480ab039e021c0f5872b048a049c0cf83bf0f42051c3a1822301450916426853d0b7e1c9a055c32f083a02ec18380090156072c12284c50b32163408580f4848b193c32882f1020e091427985eb0bea01bc06280d107220e9c06e8602848b041c1bb80d709d217b40a2c23f0e9103d61bb80d7818a0cec07a40ab83d20cbc20e830700120dc41b981cd0156035c083854d028a06941948245049a0f941d2839b08e5051617782ed00120004217814510810c1e08e8307023a17e42ca85c70012179c058837101760cbc29e82a310990c1e0e583068a9b07ec0fb83208a97040c050453d8e4a04a43934501815e191a07fc37106e6069407f81c8828b051423840d781ae179208ec11d05fa000416385450a4e02ec19780b505fd11ae06d883281ff03fc0f2411d823a0bf4004846b04e209d444044ef815e068c06885b90d8108ce058823288d70004196800105fa0b1c20e80bb05ff0bf43a782ff08d50b1e16382e289d70b344364473907203421ebc63b01b60f5a235c74d04ab0a5415a423385fa033c154874c823b002412a82fd0bce223c119837b03960474062833b08d6042c23442558bca064427640098f220bcc23984ef05e611cc2a482f308e61814179847304aa181c1bb81cb0be2) (ReplayFast.packedGroup 6 0x212a0cac1950edd09fe155813c84b71f940d8873e84ab09cc13682b682b309bc13382b481d70a0c38081588077068c19d834f01d60f241e8803a84a70f8c1ad4025865e009211bc235046e0dcc081825a849f0a5c19e827c848f00cc1004025804a1954109864a804b091c32882610c96085c012865905160804019864d0ca6023c112821d0cb6195c0b381be848f192c10b82130cb200d432a403f807e091a092c3f702c2055437c402980520492119c7a50f52083c34d40498466012417a4247854a080a119c68d0d0e081c344422183be18e210cc26f04ce0aea0f5c0770355073e0e7805e83ab010406a41cf85e60744428884e80bf0bcc18b81cf05e605bc17e82a7062a08ac21282d1044a0884170835103aa08cc02f82190f061ba4117809103d5017e38c87fd0f121b340b0828500bd086610c82050e1d08ce403877f0e220866048816109e6150427841eb8a2a1504289405f804e017a0eac83f053200e401f881e80bf04d402f41d3869e075419a883c839f20ac17981cf062d074618e831b06e9073e143832f0fb6073c40f8083010220fc11287d3040a1f2a0e7c13f108506fe026837f037d06ee150837483731fbc15a41b385520c1c02bc37b00ad0696146864105c50676132826f05c5064e2ed82a90bb106261b8831482f30a6415c415f826a0562098c0f90261032619e80c882b30a0c0af4147854a0a4a098c65d028e1bb40ad8702825b04c409641478cba05743764133855e0ab4322404f809e0b12098c66d06ba04c2090c29f024104b609986ad025a1a12099c14702661d420a3c13902561e4a096c139025a1a4a08ec6af02331a140ae869881eb03d43e281190d4903d607a8119040a1a9a07ac0f50d55046610682130f8504363ec815d0f39040608086ab0fae08543e241018202084410b86a482031ab410987c681f7152c43280a110e600e207bc73b042619ea029c0530d361a84108869e80a7173410b8052815b0c9c05640f584121f3a077c24f0f9103863b081630e2e05843b040df8ed2059c37f40a982ba1dba04ac76b0f3e05743ef407f8f3205743b240638ece05743cd405785520c32029c2130f5100ee36080f303a5005e054806105c202a40e5806103ce014c01d806100a601fc03180a905e2072c0f38017065e05b407080df00ae006c0828253048d00ee16f803a802f06a400b809480770bbc159816d01c200ec0a040d785c201fa054c1cb00c6018417281e70152035c07a811d03da0cec07b852d0ad615f40d1834f06ee03ba07bc19102f103d608580f501ee16ac31a80af028e18c207bc10b0322166c057838c81eb0b940f6833b01ea03ec2de85af06ee068c1a7819d07960f341e983ed01ee074a07dc0fb0c7a0e9431b40fb815e031407d40f5818a0cec085837b03220ecc0c880f5018a185c05780fb8346036c044819d06ce19941e540d78232035c0c9863281af035c0c8810c81af031430a85a50c4e068c057863b01120f541b581ba81530b9406b80a9097a12cc25584b509820dec0f6833b03460d3c077c63b07aa0f4c1e6836d01f61b02054c0d7015213241e1850a8153031406b833b01de131c26b84cb0756068c05440ef81ea041c06284ef0a21035e08c850909aa143c291810701fd02560d480130311014e04a805310ba018204ac15901de025403080630202014c02d81cb03ce0cbc11380bb01ae0ebc27385610ad614b40d9857281af064406b81788343010c069415980c2018c08080ef02b2072c0f38179032208620bcc5290ab615440f5854e82b30184031810101de016c0e581e701ae073c1c485bd0b5e16ac0d1834f067603140dc80eb88020eaa06bc10b06f60644075859b0cc2035a075c179015e03aa07fc0af01fd040608c805b02b2072c08041598396079c0ac403b807621240924193832218420c4c085005502b6056824881a31ff440382090d99030601c825a80a7018c030813f01a20bc40e5818901760cbc0b481e700a603040c9854f0aba08fc13f419385fe064a060c2a703420d1c200840307a20ffc060883d069a0d3c2b441a180860af406a839103420f240ce405380a6158c3148043047e1b32029c0530326014c297857f0ada042407f4193808619fa0c4c061054e016c0f38189068e102c20083a307320f440c984b3034a13220c9c1d1095612d40c984c083a307440d2837709ad06260ac84be8203079c08040d1852a0ad413480d100c203bc0e581e70356062210cc52d0ac215f42b581eb86760eac06d834f0346086420041cf8b46183c07a8624831302ec06a8093058505e630981790c2d040608c810d0322169430881790c2903be02d806300c2072c0f38189020212f425584b3096a12e41bd80ee820304041bd81d10992140c28584ff020e0d0c23541a5820e02bc4434193834618ea0c4c11902b3142426a81790a1d04762b081910a9d04662bd8559032212fa080c51f09a6148407a850681ff068c1eb40a9869e06e4200402b815200aa070c05901bd027e03e823680a7027c2da403b8076014a06fc2cd02a103461448254818315942b780df0af1027e18080b50ae901fe089816c80c7215c030405386e2018a028c05300a2041201cc039040501e6347815502c61eec3d8820f0d4501d602c810480c70a8c09240618012018c03a807900fe0c94030407f8012)))) (q (q (ReplayFast.packedGroup 6 0xdcc18a40fd81c60412031c0630fa103a61418827105200b206ec2830e9d03160b382c101d502e620a80dc816f216c02d80ff0ed2056c3ce409f845e06fa042c0fb01e901d6143817880bf017c09a81370da101c60e381c500ea096a02fc76f0fc204e4358403d807a080a01dc007082500760b181350111006615482ad0b11005616d82dd020d003600a801905e200340dd8316801b072c042801500320bc4038833b00be003418a82d10b66113a006c043013e00ec00e8113001a03a405b8429015e1cac0b880fc80bf027c08a801d001a017a038c00d013e045400e844b00e210ea042c09f022a00740068433088601c6021805f816e035200cc1110032075405c842c803303a400c803b0322063424581cb08d900660db81d50399005601d816f002a006404280c504f6045400a826d04e60034101805f04020ccc03880c283ab09b40888273056a0502074c27b022a0074136800d065a1dbc05b80e8818b09b413d832d022a0314161403d807a1ad2055c34f015506ee139826d0575050e0858043071e015a096c29d0375003e007824e8043003c010410d801e2102063c00f018d041e007827c81ff03fc0aa86f281ff1d740ab86e281fb0444393405586e20c5a00fc055003d039e083842081bb04343b440c5803a003405b40b984aa04b2055c0db052900ee01d8323022206d4089817d020609ec00e801504920dcc05540b1815e0104069409f84f609b4196403b816211dc23f809f08f200ec24140b1822a044408b409f88b211f406e801d001a079c2418471069a110405b862d015e0e8c20c848304f609b408983330e561c940ae835e80e308140a1401f82d2088200dc2150f5d003e00d80c504f209ac1958071003e07d400781fb0ffa204412580b903a901c60fb88068037031405880ff09460ddc24e825f069a006c07384970476027c038847b086e127c0c882e905520fd2073c0c503f209e4135832b101e039c06280b109460ddc24e834d0036097c07f827904d60cac0fb88070462081c1a040e783f209e4135832b03ea07dc3fb401b83de006a062c0fd094607dc0fc81fb064208dc244849708920314230849d069a02c41bb80ff004a037408380e7047a08fc23d849f084a10da073c1ef01cd03f613c826b065603f40f682050496007c00781f701721d020f6c0fd03ee09e4135832b03f6081440440fd83ea09e4135832b03f207dc3fb80b103ee07e40fd823701fa126c22f83a5088d06be1bd82a90dcd03fe05881f703f60cec14940b184f209ac19580ff08ca01c424c84a1003e07d400781f9089a02e405881af03aa1ce4117873683ab08143a441af83ee1d0207fc465094a0374254834d01fe06bc083844c835f0a5425040ff86f20ddc253409f83ee07e404f40fd83ee07ec190848681cf0bac07e401b803611ea05fc28503e1022601382830e0200b2038c1f703f208d200dc791003601c405f81cf08c6119421f833b06f6042c062846908c101c600d854d08b9006e05f8279003e003c084801b03ce08b403881ad016e02242a68485015e036c1a780e70746106441e848c811309e4135848f039611bc19681d480e308b400d81e7017e08ec00f8279036e06bc038849b01121252038c10901fe1244130807103da037424941ed818a07b41d4862c81ff042407f422d8036079c05f844501b611441a7810904f2007c135800f035a02dc226832d06ee0354129808d034703a43b7401b839e006c007806b04d609dc0fa81f905c608b205fc1cf034610ac21e800f086210e413c801f04d609dc16b82e3086e02fc19983be8347073c21c81e7085610d421e80db03460de421b8295020e109a0d1c34f0879022613081a308ce007c0078451016e031405780890e590a5605a860084770be40fb81f9010608ea11ac2f104690a4e1908488851b0c5418b8299108907fe0ff851684d3139c05a852c84b708841ba410f90aa0eec08741d38ba6064427141bd80020b1a00bc2f3002d065603d8182830f0d5c418830a82e705cc26c8047095d05ce02280430a65045e19f853481d31f040d887348187096c3bb40bd84e209a415a400382ba0a0c09481710606000a052c27104d20aea04ec22b0629017e05280bc80bb15d42bb85710a56017c2a28377013a12e402e810901ba0d34129405f81860cbc29b809d0972011415786b10da20634067805f0aa5030e0e5855f03ce030c2bb409d822e02742a285770aea072c074855e822f15d404e85450aee14dc0f38567069e20f420b840501530abc1a3409d8f2202742a98577065e05cc14680a9065e045c04e41738aee15cc16b818b022f1f8c115870502b61dba079c19d07d1027619781170a8a03cc2a9809d039614dc0c385ac822f15dc29581e70ace074c2ba40f38aee027429581cb0aea0cbc0e9856703ce14dc2a28117032a10942b940f185ca01840b9409d8aee027414a854481d3079c061c03b0acd0276149857306f2157c295815305ae0a5c0c5855300f615d4030833b0306046c1a18361082e0f340de80f101e6030c04e80e8852f157c2ba829701760cbc01d87350f46159c0d881d70f810a5e197876e85270a542a2829303d202ec19787350f46075c3e081b10edd0a562af81e70ace00ec2ba42938f220a362a981870a6e005c2ba8315062e0b4415385408187030c082426584ca) (ReplayFast.packedGroup 6 0xcbc001403981f21f12014c0610201000e05d8857007200cc02980a310ae00e409f803302b221942a580a10f2221cc0a6801f044e00a407a834b0e921cac3a7872700061c9201cc0a30f2200e43594059822e033402c810481c30384397408781fa021a099c6b901d504b6099819280b301640f0814f0055038639982150ce902763ae875302e21da2025c7f906c60272024c04901c2012a094c4ed098a13a427984f1074a12ba092c1a3038e0b0a00dc01b0e8d047612181428233085c3584115844a03aa088c39d0586085c06a410f8386076c1ba40eb81c60a1c0f380ea81c70cbc071407f80fe17542f0819109c903ae15a83550371038e07180eb0422084c36841078e721d1410a867881fb04bc094868a81f70c7c0d14039839600e207cc2150d5503be0cd87690fae04e4355405f80be1a4409d878c819307040e180c906e903ae35e82171001038e3f88814819304140f1802a8037032400d86868193081410986888023032401e82030022038a06bc21301a90076160801c818f081436240b78516210a044c2c1011102761568604812f0be40418184812b1abc34281670cc501ee03d814c805700ac0d6407184fe0aac1db840900e1022e0e081d9020901e60f380fc803300642dd82af0b0d01a603c806880ff01fc0c7819909f901fe290818d0c4901e603c818f033213ea03cc623031a147a034c1d30bbd018e0058062802b002c04a400980120052033c00b033d0026004800c80cb0de40c340558502043a026c16701d5012e0b681510093075c0b6403f809a0e14413403987020502004c00900d2035a019c8570011007e0d3883e801f00ac0d44009801e007c17780090146089c042401f813a028a00dc20d0ee1003e00d801f0146054c007803e803f0c640078033001602e4018820d0426018c1fd800b003d00ce007821902a6028c415886c803f007c3e4403180160472014c00b00c603bc00f820902310086008883e80370c6400d80a2801f003c20380290146002c158802104520212010c8650566028c00781530312019c0f481e5062a045401080a0803f002c03f400f801e028c0b58847027e006e114800b0201003e0078847027e0c62007c0a302a613ac18a400b801e002c00d815300a5003e00f800b001e00c400d830f051a00e200fc01b00160c3c1438049001a054c158801f009607a2007c1cf00360b2c0a9800b050e01240068033001e0f7a01cc225007100c6115801a803f006c0058049001a005200dc00b00360154067401b8036015402481648037002c00d815300c204fc0bf801f0d7e012402a886703720a240df838280370154024801b02ca01240a9803103e2054c024803110da099c13a832d00360e0a02ac15300c20c52024c0a30016015402480ce807f0734033806503d20a1c42281bb10861fbc063803e809302ec024407186f60d22024c0a302a6002c02a805300aa054c030800b027e0654024813703e101260db818b00e2012402e4071816602d4294405582a6018404e4053850e0442025c10710c100e60258039040a02da010c097004100ce1678032809707140aa81610de100be0e888368017002c0a9802e807307d40aa81610ddd00ce0ef814a805f018418b402990ca01540e580330281006e02580288017002c01785d10396006a014c40d015e0d6200dc02f0016054c0f485d10052006c005814101f207740ef80328053054c0f48153033a002c2e8801b02820e0401481dd0071012e0cb818b0db500be051801b8036002c01781cb0ba1006e113801a805f089c0174049815e167a017c00b003601242e8401b8036002c0a9802f01f60554137886d00a501260a083810037002c024816302aa05ac00d403f86de076c0e44033854600a2005c03300160f6c03883fd007e07b41148039809605840ab81d5038a083c341403380160ff4019807102fe05f417b803900f101c600581788067002c0a981bd02fe002c0f682290249002e019882d03f2002c0a98061062607fc15f881d055e0aa40fb804309c100ce00f815b0306054c030808b00e206d4019812c80e3056c0a9806102ee01c20c1c15b02a601ec03080710305056e0a9879102b600ce019875682b707ec0ad8081036a007c096c12d0415056e0fd815302b507ee0fc800b02a60f843c887570066058a0fcc84f0016054c000c869000207a40ef81cd067e0dd20fbc4ad032e14e20fac3310eb1071637081570eb5012e025815503aa1a0432f410785920d4c083400b839e002a0a7c275029d04b6096820280170714005879102c9002e3c8815300c21afc035800b006205040e281bf03e205dc12d8257020a07740714165837e02ec0b241f1849a0c120bcc3fd007e01e20b1c04902c605e20b2c3a10da6059439141c582a60714147822910d204920e2c14102a607b40e28177020a0b2c03082e303e20dd412c820a83e3077c41a41ed87fa00fc0248155003507563af81570dc9034e05980d2838f02440498670824b054c0d28124838b077402c886a837f044c0cb81b789ce09a402e41798cfa1fcc35d82070d85006e119817900361a720bcc20704121a82017c02f02f21a1c10b877482f30844109868c82b701840c1413782b221b2089c113016602d42554113897202bc26740e184ea06aa06fc0e101be1f62088c19d05690056158801481ff)) (q (ReplayFast.packedGroup 6 0xcc01d821d008100160238025000a1e22004c827003e1eca002c047004a001405d81fd039e007402980090d9a205c00681470f2e04ac02b824b04a22042029c053004a1c62029c05303fa0c22029c0bb0dc61c2c36a87190522047c0d887068093007418a4047803a0c62022c01d0021010e024816d0292214a01dc127006603bc05b804280670cbc3fe4017802e00e2014c32f017606dc004401d803a0b841128033003a00140148066803b051408a81a5044a03ac01d8053041602ec00e8251008d00ee05d803300ba03ac02981cb003a002c07081b702260bfc0d783008067016c08a803300b60692019c03300b6089406780bb00c201640db8113055a011401d4061805a002202dc22505c2000402d8001020100ce0198133014608a4000803300d9016e067805b01e9011e00587dc8083205c38c8789018a203a016c04700dd007e141801e804f009c01640198032018400180230226010405a80b3008a149200cc12d003202d40114061865e033c368405f88460484188404f8016005200ec34b0039005e00b80008007215c001801581760d2c03840038146000c03280148007000c00a81308007002c0a980a30452013c0018100809f00cc0d24035851600d201cc7db007202ec398403980720a2402740398fae00e4148804f8ed206c408f87be804b09940124035853200d2026c28b0069012e13782670069003600680d0807f0d543f7403d8fde00d2015c08b005500d615a8005057500be14c8025805e001420f4023865e007605d800880030cbc000801d05fa033c02f401d80020bf4005801d065e033c02581730da100760058001105e170417e80cf009608f419788148003002c00086050c0e00942a480ed0bfd000603081cd00020c52006c00d0426031a008c005063100363fe87f5041a1af2002c2b3009e0ac4019800d1042019c07f8189021a0cbc0028251007a00440ec8328800b001400b80f4800b01dc03d80350566013c09382fd044e08741008007107e008c002801d007e037c047820d0df50076049808d079e0074389403f807e023c3ea80890ed100fe37e80890db9001603a803f058201f40028663009a1a1203ec66b009a1a2a002c091000a197a01fc6690d8e024435440238046013c09382fd007e01d404082c100fa1a2402686668103005c354407d81d2197c04f868a807f008c09382fd002e01f43b386fb0f9a059c141803e80fb01f410687d480fb0b0410686ff009a1da203dc04f002e0cbc3f14077809e208203ac00b012900b60058135005900161418303012602443348667058208bc16c83ef07e6206c1da80050059005e00b806680e7154c05d832f0b3e02bc0044015802a0282001c0330006033a038c32f0011018e3ed81190fc100c608180c0803f057442a401582a6005403d826704de002c1238084802b02e40188015006202e403e801f041a018a00ac217002901be02e80b50a49010602e8041008d01b6080807501e9016608380f7020e085c02c401184e20042033c317009e0c52032c79102d6028a02dc299009e211202cc67b042219da004c0090e91015e0b380be8013002402c873e80131d2402b867f0516002415a8299041a1d0202bc0570cfd002633f873500b61b6404680090e9e0bf4392813502be0ec41e0806680b71c9433f8735026a002c00480dd004e00b41d883f10e9e0bf402d88270e85016e032821f0e7d002639a8009024e19fc097813b0e4e1d3414d88448013002436c822900ca1cfa004c2e10cfe002402bc0570e99002602d803300121cd43a4800b01221362032c74900b3084c33f4057842e1d22027c22b001302ec004830f03a2013c187800900ee0744170803303960494094404f801601dc0d14047815e14ea01dc2430d9100be14482b480030004030831700c200bc08781e8805f011c030802f009e00ec2118116809f0004019800b02e60352023c1cf000301840ce81450bce00040c0817f010203cc02381a5024602ec07d4047828a179c000800b09b2171c1fe85c1048206940b986cc8087021c37b40258a4e165c01280430b2a0aa405d804f01f216040678047083a19ea027c595098a09140d781cb0b19009602780fd0b1e009402185950486131403e82390446026a021c59100661314021859906ee015c19d858d03961604157889a80af0ddc1a2840b0732034a027c05700ca1314021810b00b216540e7858b00de013a02cc4c500860da40d782e905ce16342c5858f0396020c2c080710236016404b40658066165417487910b15015e03284c50066165402b83f9080a00cc09b40658086042c032858d035e0af42ca8397039e032c1f5858a80cb042c021802500ca046c08b8077019201b4027c09907160e54027406580860194037858b039e072c2ca85810096015c1dc813c80cb042c021811d013216541c381cf077a0412027c0d30b2100960308025009e165401982f1098a163c293804302160f9c1c58395083a0682027c02500c2165c17281b2804b165c03082e508ae115401280fd0b1e0bc417c85950b16090c1bd82a903de13142cc8593069a0d04032833906760cdc16982d50b1a098c066837d10e6036409c840b08020f641de825d009e07cc03980f08273165c07e858f05e204de2ca82a9068d03f611f823d01f904160ba858a81fb165401984c481f3) (q (ReplayFast.packedGroup 4 0x22000c0010031003600080bc80130024002c7cb000a1ac2004c0630d6200e410680350fa5001e00080ce800b084c01c400180120114023804b000a00740e7804900020bbc026821b004203d2002c045039a001402380a7008a00740e7805f00a2001c009803700f200ca002c00d000a011402380a50fde002408b80ad006200aa006c01d01fd001600e8188800705b400780428003008c006818d0006000400e8821000a1672000c023001a0634000801103ce156430a80db01620e4c1cf80e700e50046006810900460634001800103ce00442ad8617015e036c0588393073e014c07240118002079c01183770022102c0544011821206341cc80b10aa202ac02e400d817600ec03840038046000c014800d0036063c008400d8082005c0c7802701da003200bc01701da007a014c1990051001611f8004804700b4011405381220012007c00f02f607aa001c00300fd010600180688077000c0894033800601aa013c0030979007e00184f68037000c2634017800612c2008c00309a500360018518801300744104005803a005c008815305fa00140b48039044e088c01980090f0e1e043ae805502de02740a3801a8013011c00480250d9900260198285008e005c0a9801d05fa009c1d883f10012009440b4005808e009400e82fd000a) (ReplayFast.packedGroup 2 0x48015017600040078003005e002a001c001001e000c00780048007030c06b82c28003038c113832f022200740f3800303960002002c005000e00340e581ab03ce013a007c00f044e0a2c00e816d009a00f40ef803e801f002400a400b804a082a004c00b065e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13379 : (runProg 6 (evenMask 217) (s13379,get4 s13379 0) p13379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h58 h68 h76 h82 h88 h90 h96 h100 h102 h104 h112 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112) u128 128)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u106 := (R u112 (R u110 (R u102 Z2385 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u107 := (R (R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108) u124 124)
  have good : Claims4 f s13379 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7767 u58 58),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1762 u100 100) u106 106),Z3858,(R (R Z5410 u109 109) u124 124)⟩,⟨(R u79 Z343 79),(R u49 Z2547 49),(R Z4364 u124 124),(R (R Z6748 u68 68) u82 82)⟩,⟨(R u79 Z748 79),Z2874,Z4830,(R Z6956 u88 88)⟩,⟨(R (R Z1179 u88 88) u95 95),Z3375,(R Z5057 u78 78),(R (R Z7265 u82 82) u104 104)⟩⟩,⟨⟨(R u65 Z34 65),(R u110 (R u102 Z1958 102) 110),Z3882,(R Z5500 u109 109)⟩,⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R u113 Z2634 113),(R (R Z4668 u106 106) u124 124),(R Z6790 u68 68)⟩,⟨Z966,(R u113 Z2947 113),(R Z4902 u126 126),(R Z7050 u82 82)⟩,⟨Z1235,Z3454,(R (R Z5097 u78 78) u109 109),(R Z7409 u88 88)⟩⟩,⟨⟨Z158,Z2040,(R Z4062 u76 76),(R (R (R Z5845 u106 106) u109 109) u124 124)⟩,⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R u49 Z2706 49),(R (R Z4750 u76 76) u126 126),(R Z6853 u68 68)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R Z3092 u44 44) u58 58),(R Z4939 u76 76),(R Z7144 u58 58)⟩,⟨(R u92 Z1370 92),Z3547,Z5200,(R (R Z7500 u58 58) u88 88)⟩⟩,⟨⟨(R Z271 u38 38),(R u63 (R u15 Z2421 15) 63),(R (R Z4164 u78 78) u106 106),(R Z6716 u68 68)⟩,⟨(R u79 Z656 79),(R u102 Z2795 102),Z4781,(R Z6908 u82 82)⟩,⟨Z1088,(R (R (R Z3203 u30 30) u46 46) u58 58),(R Z4988 u76 76),(R Z7200 u82 82)⟩,⟨Z1490,Z3668,(R Z5311 u126 126),(R (R Z7565 u58 58) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7786 u58 58),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u36 Z1822 36),Z3862,(R (R Z5417 u124 124) u126 126)⟩,⟨Z356,(R u113 Z2569 113),(R Z4444 u106 106),(R (R Z6755 u68 68) u82 82)⟩,⟨(R u15 Z760 15),Z2880,(R Z4836 u124 124),Z6969⟩,⟨Z1185,Z3393,(R (R Z5071 u78 78) u124 124),(R (R (R Z7277 u58 58) u82 82) u104 104)⟩⟩,⟨⟨(R u1 Z40 1),(R u102 Z1969 102),(R Z3978 u78 78),(R Z5630 u124 124)⟩,⟨(R u65 Z446 65),(R u36 Z2664 36),(R (R Z4732 u124 124) u126 126),(R (R Z6798 u68 68) u88 88)⟩,⟨Z971,Z2961,(R (R Z4906 u76 76) u78 78),Z7080⟩,⟨(R Z1282 u90 90),Z3462,(R (R Z5120 u78 78) u106 106),Z7450⟩⟩,⟨⟨Z194,(R (R Z2134 u106 106) u109 109),(R (R Z4096 u76 76) u106 106),(R (R Z5872 u124 124) u126 126)⟩,⟨(R u107 (R u79 Z551 79) 107),(R u113 Z2731 113),(R Z4755 u78 78),(R (R Z6866 u68 68) u104 104)⟩,⟨Z1057,(R (R Z3096 u28 28) u44 44),(R Z4949 u76 76),(R (R Z7157 u58 58) u104 104)⟩,⟨(R Z1393 u95 95),Z3572,(R Z5206 u124 124),(R Z7529 u88 88)⟩⟩,⟨⟨(R u102 Z289 102),(R u113 Z2527 113),Z4190,(R Z6723 u68 68)⟩,⟨(R (R Z695 u30 30) u46 46),(R u63 Z2815 63),Z4786,(R (R Z6916 u58 58) u82 82)⟩,⟨(R u94 Z1110 94),(R u63 Z3241 63),(R (R Z4997 u76 76) u109 109),(R (R (R Z7208 u82 82) u88 88) u104 104)⟩,⟨(R (R u94 (R (R Z1551 u78 78) u90 90) 94) u126 126),Z3756,(R Z5325 u124 124),(R (R Z7617 u58 58) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7822 u58 58) u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u36 Z1830 36),Z3873,(R Z5441 u124 124)⟩,⟨Z369,(R u113 Z2575 113),Z4484,(R (R (R Z6763 u58 58) u68 68) u82 82)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z2906 u104 104) u128 128),(R Z4848 u126 126),(R Z7008 u58 58)⟩,⟨Z1192,Z3432,(R (R Z5081 u78 78) u106 106),(R (R Z7313 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z66 65),Z1989,Z3988,(R Z5644 u109 109)⟩,⟨Z472,Z2680,(R Z4736 u76 76),(R (R (R Z6805 u58 58) u68 68) u88 88)⟩,⟨Z977,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z4920 u76 76) u78 78) u126 126),(R (R Z7088 u88 88) u104 104)⟩,⟨(R u26 Z1296 26),Z3491,(R (R Z5136 u78 78) u124 124),Z7459⟩⟩,⟨⟨(R u65 Z221 65),(R u108 (R u107 Z2217 107) 108),(R (R Z4120 u76 76) u126 126),(R Z6167 u58 58)⟩,⟨(R (R Z588 u28 28) u44 44),Z2753,(R (R Z4763 u78 78) u109 109),(R (R Z6882 u58 58) u68 68)⟩,⟨Z1075,(R u63 Z3140 63),(R Z4954 u76 76),(R (R Z7174 u82 82) u88 88)⟩,⟨(R Z1469 u30 30),Z3589,Z5219,(R Z7537 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),(R u113 Z2531 113),Z4254,(R (R Z6730 u58 58) u68 68)⟩,⟨(R u15 Z727 15),(R u127 Z2840 127),(R Z4797 u124 124),Z6937⟩,⟨Z1130,(R u127 Z3254 127),(R (R (R Z5037 u76 76) u106 106) u109 109),(R Z7248 u82 82)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3813,Z5349,Z7738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7852 u58 58),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1894 u38 38),Z3878,(R Z5487 u126 126)⟩,⟨Z378,(R u113 Z2623 113),(R Z4644 u124 124),(R (R Z6779 u68 68) u88 88)⟩,⟨Z887,(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z4895 u109 109),(R (R Z7021 u58 58) u104 104)⟩,⟨Z1201,Z3437,(R (R Z5087 u78 78) u126 126),(R Z7401 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z2027 u104 104) u111 111),Z4040,(R (R Z5691 u106 106) u124 124)⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z2696 u100 100),(R (R Z4744 u76 76) u106 106),(R Z6845 u68 68)⟩,⟨Z986,(R u63 Z3023 63),(R Z4934 u76 76),(R Z7130 u104 104)⟩,⟨(R Z1362 u28 28),Z3515,(R (R (R Z5185 u78 78) u109 109) u124 124),(R (R Z7473 u58 58) u104 104)⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z2235 107),(R Z4130 u78 78),(R Z6707 u58 58)⟩,⟨Z618,(R Z2776 u38 38),Z4768,(R Z6900 u58 58)⟩,⟨Z1080,(R (R Z3199 u30 30) u58 58),(R (R Z4964 u76 76) u124 124),(R Z7192 u82 82)⟩,⟨(R u94 Z1479 94),Z3613,(R Z5295 u106 106),(R (R Z7550 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z331 79),(R u113 Z2537 113),Z4322,(R (R Z6741 u68 68) u104 104)⟩,⟨(R u15 Z735 15),(R u127 Z2852 127),Z4810,(R Z6945 u58 58)⟩,⟨Z1168,(R u63 Z3266 63),(R (R (R Z5050 u76 76) u109 109) u126 126),(R (R Z7258 u82 82) u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3828,(R Z5400 u106 106),(R Z7751 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7779 u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1814 u100 100),Z3859,(R (R Z5411 u109 109) u126 126)⟩,⟨(R u79 Z346 79),(R u49 Z2548 49),(R Z4366 u126 126),(R (R Z6749 u68 68) u82 82)⟩,⟨(R u79 Z751 79),Z2875,(R Z4831 u106 106),(R Z6957 u88 88)⟩,⟨(R (R Z1180 u88 88) u95 95),Z3378,(R Z5058 u78 78),(R (R Z7271 u58 58) u82 82)⟩⟩,⟨⟨(R u1 Z36 1),(R u110 (R u102 Z1959 102) 110),Z3883,(R Z5506 u124 124)⟩,⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R u113 Z2635 113),(R (R Z4672 u106 106) u126 126),(R Z6791 u68 68)⟩,⟨Z967,(R u113 Z2953 113),(R (R Z4903 u124 124) u126 126),(R Z7051 u82 82)⟩,⟨(R u26 Z1236 26),Z3456,(R Z5099 u78 78),(R (R Z7410 u58 58) u88 88)⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z2049 36),(R Z4070 u76 76),(R (R (R Z5846 u106 106) u109 109) u126 126)⟩,⟨Z512,(R u49 Z2707 49),(R Z4751 u78 78),(R Z6854 u68 68)⟩,⟨Z1045,(R (R Z3093 u28 28) u58 58),(R Z4944 u76 76),(R Z7151 u58 58)⟩,⟨(R u92 Z1371 92),Z3564,(R Z5201 u106 106),(R Z7522 u88 88)⟩⟩,⟨⟨(R Z273 u38 38),(R u49 Z2524 49),(R Z4180 u78 78),(R (R Z6717 u68 68) u88 88)⟩,⟨(R (R Z669 u78 78) u109 109),(R Z2801 u126 126),(R Z4782 u124 124),(R (R Z6910 u82 82) u104 104)⟩,⟨Z1089,(R u63 Z3233 63),(R (R Z4989 u76 76) u124 124),(R (R Z7201 u58 58) u82 82)⟩,⟨Z1492,Z3710,Z5314,(R (R Z7566 u58 58) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7794,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u36 Z1824 36),Z3863,Z5435⟩,⟨Z359,(R u113 Z2570 113),Z4458,(R (R (R Z6757 u68 68) u82 82) u104 104)⟩,⟨(R u15 Z763 15),Z2881,(R Z4837 u126 126),(R Z6994 u104 104)⟩,⟨Z1186,Z3394,(R Z5073 u78 78),(R Z7290 u82 82)⟩⟩,⟨⟨(R u1 Z41 1),(R u110 (R u102 Z1970 102) 110),(R Z3980 u78 78),(R (R Z5633 u106 106) u109 109)⟩,⟨(R u65 Z449 65),Z2665,(R (R Z4733 u76 76) u78 78),(R (R (R Z6799 u68 68) u88 88) u104 104)⟩,⟨Z973,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z4914 u76 76) u78 78) u106 106),(R Z7081 u58 58)⟩,⟨(R Z1283 u90 90),Z3463,(R Z5124 u78 78),Z7451⟩⟩,⟨⟨(R u1 Z200 1),Z2145,(R (R Z4114 u76 76) u124 124),(R (R Z6027 u58 58) u68 68)⟩,⟨(R u79 Z555 79),(R u113 Z2733 113),(R Z4756 u78 78),(R (R Z6867 u68 68) u104 104)⟩,⟨Z1071,(R (R (R Z3097 u28 28) u44 44) u58 58),(R (R Z4950 u76 76) u124 124),Z7170⟩,⟨(R u96 (R u92 Z1425 92) 96),Z3574,(R Z5207 u126 126),(R (R Z7530 u58 58) u88 88)⟩⟩,⟨⟨(R Z294 u78 78),(R u113 Z2528 113),Z4192,(R (R Z6724 u68 68) u104 104)⟩,⟨(R (R Z696 u30 30) u46 46),(R u63 Z2826 63),Z4791,Z6930⟩,⟨Z1112,(R u63 Z3242 63),(R Z4999 u76 76),(R (R Z7212 u82 82) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3763,(R Z5326 u126 126),(R Z7631 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7830 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u36 Z1831 36),Z3874,(R Z5442 u126 126)⟩,⟨Z372,(R Z2593 u82 82),(R Z4496 u109 109),(R (R Z6765 u68 68) u88 88)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2907 u88 88) u128 128),(R Z4881 u124 124),(R Z7009 u104 104)⟩,⟨Z1194,Z3433,(R (R Z5083 u78 78) u109 109),(R Z7317 u88 88)⟩⟩,⟨⟨(R u65 Z68 65),Z2015,Z3998,(R Z5650 u124 124)⟩,⟨(R u26 Z475 26),Z2686,(R Z4738 u76 76),(R (R Z6817 u58 58) u68 68)⟩,⟨Z980,(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z4921 u76 76),(R Z7092 u88 88)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z3495,(R (R Z5175 u78 78) u106 106),(R Z7461 u104 104)⟩⟩,⟨⟨(R u65 Z225 65),(R u108 (R u107 Z2219 107) 108),(R Z4124 u78 78),(R (R Z6231 u58 58) u82 82)⟩,⟨(R (R Z589 u28 28) u44 44),Z2755,(R Z4765 u78 78),(R Z6884 u82 82)⟩,⟨Z1076,(R u127 Z3163 127),(R (R Z4959 u76 76) u106 106),(R (R Z7181 u82 82) u104 104)⟩,⟨(R Z1470 u30 30),Z3591,(R Z5220 u124 124),(R (R Z7538 u58 58) u88 88)⟩⟩,⟨⟨(R u15 Z314 15),(R u113 Z2533 113),Z4302,(R (R Z6731 u68 68) u82 82)⟩,⟨(R u15 Z731 15),(R u127 Z2841 127),(R Z4798 u126 126),(R Z6939 u104 104)⟩,⟨Z1153,(R u127 Z3257 127),(R (R Z5039 u76 76) u106 106),(R (R Z7250 u82 82) u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3817,(R Z5350 u124 124),Z7739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1923 u109 109),Z3879,(R Z5491 u106 106)⟩,⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R u113 Z2624 113),(R Z4648 u126 126),(R Z6783 u68 68)⟩,⟨Z917,(R u113 Z2940 113),(R (R Z4896 u109 109) u124 124),Z7034⟩,⟨(R Z1203 u32 32),Z3439,(R Z5089 u78 78),(R Z7402 u88 88)⟩⟩,⟨⟨(R u65 Z128 65),(R Z2029 u111 111),(R Z4042 u124 124),(R Z5705 u124 124)⟩,⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R (R Z2697 u100 100) u124 124),(R (R Z4746 u76 76) u109 109),(R Z6846 u68 68)⟩,⟨Z989,(R u63 Z3025 63),(R (R Z4935 u76 76) u124 124),Z7134⟩,⟨(R Z1364 u28 28),Z3517,(R (R Z5190 u78 78) u124 124),Z7486⟩⟩,⟨⟨Z247,(R (R u107 Z2241 107) u111 111),(R Z4132 u78 78),(R Z6711 u58 58)⟩,⟨(R u15 Z621 15),(R u102 Z2782 102),Z4769,(R Z6902 u82 82)⟩,⟨Z1082,(R (R (R Z3200 u30 30) u46 46) u58 58),(R (R Z4965 u76 76) u126 126),(R Z7193 u82 82)⟩,⟨(R u94 Z1480 94),Z3620,(R (R Z5296 u106 106) u124 124),(R (R (R Z7551 u58 58) u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),(R u113 Z2538 113),(R Z4344 u106 106),(R Z6745 u68 68)⟩,⟨(R u15 Z737 15),Z2855,(R Z4811 u124 124),(R Z6950 u88 88)⟩,⟨Z1171,(R u63 Z3269 63),(R (R Z5054 u76 76) u124 124),(R Z7262 u82 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3830,(R (R Z5401 u106 106) u124 124),(R Z7752 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7780 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u36 Z1819 36),Z3860,(R Z5415 u124 124)⟩,⟨Z349,(R u49 Z2551 49),Z4424,(R (R (R Z6750 u68 68) u82 82) u88 88)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z2878,(R Z4833 u109 109),(R (R Z6958 u58 58) u88 88)⟩,⟨(R Z1181 u95 95),Z3380,(R (R Z5066 u78 78) u106 106),(R (R Z7275 u82 82) u104 104)⟩⟩,⟨⟨(R u1 Z37 1),(R u110 (R u102 Z1967 102) 110),Z3885,(R Z5507 u126 126)⟩,⟨(R u65 Z434 65),(R u113 Z2636 113),(R (R Z4704 u109 109) u124 124),(R (R Z6796 u68 68) u88 88)⟩,⟨Z969,(R u113 Z2956 113),(R (R Z4904 u76 76) u78 78),(R (R Z7052 u58 58) u82 82)⟩,⟨Z1274,Z3458,(R (R Z5100 u78 78) u124 124),Z7444⟩⟩,⟨⟨(R u36 Z160 36),Z2083,(R Z4076 u76 76),(R (R Z5850 u106 106) u124 124)⟩,⟨(R u15 Z518 15),(R u49 Z2719 49),(R Z4752 u78 78),(R (R Z6855 u58 58) u68 68)⟩,⟨Z1046,(R (R (R Z3094 u28 28) u44 44) u58 58),(R (R Z4945 u76 76) u106 106),(R Z7155 u104 104)⟩,⟨(R u92 Z1375 92),Z3566,(R Z5203 u109 109),(R (R Z7524 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z277 102),(R u113 Z2525 113),(R (R Z4184 u78 78) u124 124),(R Z6721 u68 68)⟩,⟨(R Z692 u30 30),Z2806,(R Z4783 u126 126),(R Z6914 u82 82)⟩,⟨Z1092,(R u63 Z3237 63),(R (R Z4990 u76 76) u126 126),(R (R Z7205 u82 82) u88 88)⟩,⟨(R Z1499 u95 95),Z3715,(R Z5320 u106 106),(R Z7596 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7800 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u36 Z1825 36),Z3864,(R Z5438 u109 109)⟩,⟨Z365,(R u113 Z2572 113),(R Z4464 u124 124),(R (R Z6761 u68 68) u82 82)⟩,⟨(R u49 (R u1 Z821 1) 49),Z2884,(R Z4842 u106 106),Z6999⟩,⟨Z1188,Z3395,(R Z5075 u78 78),(R (R Z7291 u58 58) u82 82)⟩⟩,⟨⟨(R u1 Z43 1),(R (R u102 Z1973 102) u104 104),Z3982,(R (R Z5636 u106 106) u124 124)⟩,⟨(R u65 Z452 65),(R u36 Z2666 36),(R Z4734 u76 76),(R (R Z6803 u68 68) u88 88)⟩,⟨Z974,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z4918 u76 76) u78 78),(R Z7082 u88 88)⟩,⟨(R Z1286 u90 90),Z3465,(R (R Z5125 u78 78) u124 124),(R Z7454 u104 104)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z4116 u76 76) u124 124),(R Z6099 u58 58)⟩,⟨(R u107 (R u79 Z557 79) 107),(R u113 Z2739 113),(R Z4760 u78 78),(R (R (R Z6868 u58 58) u68 68) u104 104)⟩,⟨Z1072,(R u63 Z3127 63),(R (R Z4951 u76 76) u126 126),(R Z7171 u58 58)⟩,⟨(R (R u92 (R (R Z1444 u76 76) u90 90) 92) u124 124),Z3575,Z5214,(R Z7531 u88 88)⟩⟩,⟨⟨Z300,(R u113 Z2529 113),Z4242,(R Z6728 u68 68)⟩,⟨(R (R Z697 u30 30) u46 46),(R u127 Z2834 127),(R Z4792 u106 106),(R Z6932 u88 88)⟩,⟨(R (R Z1125 u82 82) u88 88),(R u63 Z3247 63),(R (R Z5000 u76 76) u124 124),(R (R Z7213 u82 82) u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3773,Z5344,(R Z7632 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7831 u58 58) u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u36 Z1834 36),Z3875,(R Z5452 u124 124)⟩,⟨Z373,(R u113 Z2621 113),(R Z4512 u126 126),(R (R Z6772 u68 68) u104 104)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z4882 u126 126),(R Z7019 u104 104)⟩,⟨Z1195,Z3434,(R Z5085 u78 78),(R Z7381 u104 104)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2024 u104 104) u111 111),Z4004,(R Z5651 u126 126)⟩,⟨(R u26 Z478 26),(R (R Z2694 u100 100) u124 124),(R Z4739 u76 76),(R Z6839 u68 68)⟩,⟨Z982,(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R Z4922 u76 76),(R (R Z7094 u58 58) u88 88)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3496,(R (R (R Z5176 u78 78) u106 106) u124 124),(R Z7471 u104 104)⟩⟩,⟨⟨(R u65 Z226 65),(R u108 (R u107 Z2224 107) 108),(R Z4125 u78 78),(R Z6567 u58 58)⟩,⟨(R (R Z590 u28 28) u44 44),Z2764,(R (R Z4766 u78 78) u124 124),(R Z6894 u104 104)⟩,⟨Z1077,(R (R Z3175 u109 109) u126 126),(R (R Z4961 u76 76) u109 109),(R Z7185 u82 82)⟩,⟨(R Z1471 u30 30),Z3593,(R Z5221 u126 126),(R (R Z7539 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),(R u113 Z2534 113),Z4304,(R (R Z6734 u68 68) u88 88)⟩,⟨(R u15 Z732 15),(R u127 Z2847 127),Z4800,Z6943⟩,⟨Z1154,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z7254 u82 82)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3826,(R Z5351 u126 126),(R Z7740 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u110 (R u102 Z1955 102) 110),Z3880,(R (R Z5492 u106 106) u124 124)⟩,⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R u113 Z2632 113),(R (R Z4656 u106 106) u109 109),(R Z6784 u68 68)⟩,⟨Z949,(R u113 Z2943 113),(R (R Z4897 u109 109) u126 126),(R Z7036 u58 58)⟩,⟨(R Z1204 u32 32),Z3451,(R Z5094 u78 78),(R (R Z7404 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z2036 36),(R Z4048 u126 126),(R Z5706 u126 126)⟩,⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z2698 u100 100) u124 124),(R Z4748 u76 76),(R (R Z6847 u58 58) u68 68)⟩,⟨(R Z995 u28 28),(R u127 (R u107 Z3056 107) 127),(R (R Z4936 u76 76) u126 126),Z7135⟩,⟨(R Z1366 u28 28),Z3536,(R (R Z5191 u78 78) u126 126),(R Z7488 u58 58)⟩⟩,⟨⟨Z261,(R Z2319 u46 46),(R Z4140 u78 78),(R Z6713 u68 68)⟩,⟨(R u15 Z622 15),(R u102 Z2791 102),Z4776,(R (R Z6903 u82 82) u88 88)⟩,⟨Z1083,(R (R Z3201 u30 30) u46 46),(R Z4983 u76 76),(R (R Z7195 u82 82) u104 104)⟩,⟨(R u94 Z1481 94),Z3639,(R (R Z5297 u106 106) u126 126),(R (R Z7556 u58 58) u88 88)⟩⟩,⟨⟨(R u79 Z335 79),(R u113 Z2540 113),(R Z4350 u109 109),(R Z6746 u68 68)⟩,⟨(R u15 Z741 15),Z2859,(R Z4812 u126 126),(R Z6951 u88 88)⟩,⟨(R (R Z1176 u88 88) u95 95),Z3326,(R (R Z5055 u76 76) u126 126),(R Z7263 u82 82)⟩,⟨Z1712,Z3832,(R (R Z5402 u106 106) u126 126),(R (R Z7753 u58 58) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7781 u58 58) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u36 Z1821 36),Z3861,(R Z5416 u126 126)⟩,⟨Z353,(R u113 Z2568 113),Z4440,(R (R Z6754 u68 68) u82 82)⟩,⟨(R u15 Z759 15),Z2879,Z4835,(R Z6964 u104 104)⟩,⟨Z1183,Z3392,(R Z5070 u78 78),(R (R Z7276 u82 82) u104 104)⟩⟩,⟨⟨(R u1 Z38 1),(R u110 (R u102 Z1968 102) 110),(R Z3976 u76 76),(R (R Z5508 u124 124) u126 126)⟩,⟨(R u65 Z437 65),Z2647,(R Z4724 u124 124),(R (R Z6797 u68 68) u88 88)⟩,⟨Z970,(R u113 Z2958 113),(R (R Z4905 u76 76) u78 78),(R Z7067 u58 58)⟩,⟨Z1280,Z3460,(R (R Z5101 u78 78) u126 126),(R Z7446 u104 104)⟩⟩,⟨⟨(R u36 Z161 36),(R u107 Z2125 107),(R Z4092 u76 76),(R (R Z5866 u109 109) u124 124)⟩,⟨(R u79 Z550 79),(R u113 Z2727 113),(R Z4753 u78 78),(R (R Z6856 u68 68) u104 104)⟩,⟨Z1048,(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R Z4947 u76 76) u109 109),(R Z7156 u104 104)⟩,⟨(R u92 Z1376 92),Z3570,Z5205,(R Z7528 u88 88)⟩⟩,⟨⟨(R u102 Z286 102),(R u113 Z2526 113),(R (R Z4188 u78 78) u126 126),(R Z6722 u68 68)⟩,⟨(R (R Z694 u30 30) u46 46),(R u63 Z2814 63),Z4784,(R Z6915 u82 82)⟩,⟨Z1095,(R u63 Z3239 63),(R (R Z4995 u76 76) u106 106),(R (R Z7206 u82 82) u88 88)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z3739,Z5324,(R Z7604 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7802 u58 58) u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u36 Z1828 36),Z3866,Z5440⟩,⟨Z366,(R u113 Z2573 113),(R Z4468 u126 126),(R (R Z6762 u68 68) u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z2886,(R Z4847 u124 124),(R Z7000 u58 58)⟩,⟨Z1189,Z3399,(R Z5080 u78 78),(R (R Z7292 u58 58) u82 82)⟩⟩,⟨⟨(R u1 Z45 1),Z1978,Z3986,(R (R Z5637 u106 106) u126 126)⟩,⟨(R u26 Z471 26),(R u36 Z2667 36),(R Z4735 u76 76),(R (R Z6804 u68 68) u88 88)⟩,⟨Z976,(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R (R (R Z4919 u76 76) u78 78) u124 124),(R Z7085 u88 88)⟩,⟨Z1287,Z3488,(R Z5135 u78 78),Z7458⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z4118 u76 76) u126 126),(R Z6165 u58 58)⟩,⟨(R Z586 u28 28),(R u113 Z2744 113),(R (R Z4761 u78 78) u106 106),(R Z6881 u68 68)⟩,⟨Z1074,(R u63 Z3128 63),(R Z4953 u76 76),(R Z7172 u58 58)⟩,⟨Z1447,Z3578,(R Z5215 u106 106),(R (R Z7532 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),(R u113 Z2530 113),(R Z4252 u126 126),(R Z6729 u68 68)⟩,⟨(R u15 Z726 15),(R u127 Z2837 127),Z4796,Z6936⟩,⟨Z1129,(R u127 Z3253 127),(R (R Z5001 u76 76) u126 126),(R (R (R Z7214 u58 58) u82 82) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3810,(R Z5345 u106 106),(R Z7734 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7832 u58 58) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u36 Z1837 36),Z3876,(R Z5453 u126 126)⟩,⟨Z375,(R u113 Z2622 113),(R Z4624 u106 106),(R Z6776 u68 68)⟩,⟨(R u26 Z875 26),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R Z4887 u106 106) u124 124),(R Z7020 u104 104)⟩,⟨Z1198,Z3436,(R (R Z5086 u78 78) u124 124),(R (R Z7382 u58 58) u104 104)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z2025 u104 104) u111 111),(R Z4024 u106 106),(R Z5690 u106 106)⟩,⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z2695 u124 124),(R Z4743 u76 76),(R (R Z6841 u68 68) u104 104)⟩,⟨Z983,(R u63 Z3019 63),(R (R Z4930 u76 76) u106 106),Z7129⟩,⟨Z1341,Z3512,(R (R (R Z5177 u78 78) u106 106) u126 126),(R Z7472 u104 104)⟩⟩,⟨⟨(R u65 Z232 65),(R u108 (R u107 Z2225 107) 108),(R Z4127 u78 78),(R Z6627 u58 58)⟩,⟨(R (R Z591 u28 28) u44 44),Z2768,(R (R Z4767 u78 78) u126 126),Z6899⟩,⟨Z1079,(R (R Z3198 u46 46) u58 58),(R Z4963 u76 76),(R (R Z7188 u82 82) u88 88)⟩,⟨(R u94 Z1478 94),Z3595,(R (R Z5293 u106 106) u109 109),(R (R Z7549 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),(R u113 Z2535 113),Z4318,(R Z6738 u68 68)⟩,⟨(R u15 Z734 15),(R u127 Z2850 127),(R Z4808 u109 109),Z6944⟩,⟨Z1167,(R u63 Z3265 63),(R (R (R Z5041 u76 76) u106 106) u126 126),(R (R Z7256 u58 58) u82 82)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3827,(R (R Z5398 u106 106) u109 109),(R Z7747 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u102 Z1957 102),Z3881,(R (R Z5493 u106 106) u126 126)⟩,⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R u113 Z2633 113),(R Z4664 u106 106),(R (R Z6786 u68 68) u104 104)⟩,⟨Z960,(R u113 Z2946 113),(R Z4901 u124 124),(R Z7038 u82 82)⟩,⟨(R Z1208 u32 32),Z3452,(R (R Z5095 u78 78) u106 106),(R Z7408 u88 88)⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z2037 36),(R (R Z4052 u76 76) u78 78),(R (R Z5822 u106 106) u126 126)⟩,⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z2699 u100 100) u124 124),(R (R Z4749 u76 76) u124 124),(R (R Z6849 u68 68) u104 104)⟩,⟨(R u92 Z1005 92),(R u127 (R u107 Z3063 107) 127),(R Z4937 u76 76),(R Z7136 u58 58)⟩,⟨(R u92 Z1369 92),Z3545,Z5193,(R (R Z7494 u88 88) u104 104)⟩⟩,⟨⟨(R Z270 u38 38),(R u63 (R u15 Z2417 15) 63),(R Z4160 u78 78),(R (R Z6714 u68 68) u82 82)⟩,⟨(R u15 Z634 15),Z2792,(R Z4779 u109 109),(R Z6907 u82 82)⟩,⟨Z1086,(R (R (R Z3202 u30 30) u46 46) u58 58),(R (R Z4984 u76 76) u106 106),(R Z7199 u82 82)⟩,⟨(R u94 Z1482 94),Z3661,(R Z5310 u124 124),(R Z7564 u88 88)⟩⟩,⟨⟨(R u79 Z340 79),Z2541,(R Z4362 u124 124),(R (R Z6747 u58 58) u68 68)⟩,⟨(R u79 Z747 79),Z2872,Z4826,(R (R Z6952 u88 88) u104 104)⟩,⟨(R (R Z1177 u88 88) u95 95),Z3372,(R (R (R Z5056 u76 76) u124 124) u126 126),(R (R Z7264 u58 58) u82 82)⟩,⟨(R Z1737 u38 38),Z3854,(R Z5409 u109 109),Z7766⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13379 ok13379)
