import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s26347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971125167358006) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101288661) (lf 134148203995148) (lf 15101288661) (lf 15101288661)) (node (lf 1958111) (lf 1044928579017981988) (lf 1958111) (lf 1958111))) (node (node (lf 1812045835) (lf 6715317483540607893520) (lf 1812045835) (lf 1812045835)) (node (lf 12282388631) (lf 6863008545114027376684) (lf 12282388631) (lf 12282388631)) (node (lf 6778560549) (lf 1098976173398679602) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 97861098684464) (lf 3178801) (lf 3178801))) (node (node (lf 1677893637) (lf 9298113855443775946768) (lf 1677893637) (lf 1677893637)) (node (lf 58829979639883) (lf 9298113871936450363438) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 1098953083654012936) (lf 16175194347) (lf 16175194347)) (lf 3342691)) (node (node (lf 1826971) (lf 1080966172666970136) (lf 1826971) (lf 1826971)) (node (lf 14295916693) (lf 138555109113976) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 1098993765584617484) (lf 16712130743) (lf 16712130743)) (lf 131954482479128))) (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 94569274638376) (lf 26941189349415) (lf 26941189349415)) (node (lf 1135030266031145116) (lf 1098959680724262932) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 3178761) (lf 4966613028) (lf 3178761) (lf 3178761))) (node (node (lf 1140973575) (lf 8855193839290336739344) (lf 1140973575) (lf 1140973575)) (node (lf 12550824107) (lf 123156845821996) (lf 12550824107) (lf 12550824107)) (node (lf 16040911015) (lf 1004421477447696454) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 1098993765584617520) (lf 3506491) (lf 3506491))) (node (node (lf 3691175943) (lf 10469212184) (lf 3691175943) (lf 3691175943)) (node (lf 1843407) (lf 8855419040162426601526) (lf 1843407) (lf 1843407)) (node (lf 16175194345) (lf 7969795155348894924808) (lf 16175194345) (lf 16175194345)) (lf 3309941)) (node (node (lf 1466531) (lf 1008922871206674456) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 9298239993616737894484) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130793) (lf 6567788569145960087572) (lf 16712130793) (lf 16712130793)) (lf 1116999920441557020))) (node (node (node (lf 4630814725) (lf 1135020368882270286) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688745) (lf 7822239234749645635624) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843417) (lf 134148203995172) (lf 1843417) (lf 1843417)) (node (lf 3408153) (lf 1098993765584617508) (lf 3408153) (lf 3408153))) (node (node (lf 26939175854089) (lf 7822203192758487072784) (lf 26939175854089) (lf 26939175854089)) (node (lf 2072749) (lf 9298167914032467279916) (lf 2072749) (lf 2072749)) (node (lf 132506789404841) (lf 1044957723592818776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293515) (lf 9003056040948131495986) (lf 3293515) (lf 3293515))) (node (node (lf 1946378259) (lf 1134999473395925016) (lf 1946378259) (lf 1946378259)) (node (lf 102157552558725185994768402) (lf 8855419042361449857082) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 972858889278226444) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)) (node (node (lf 8486322024707295297670) (lf 1135043453861691416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106603545) (lf 127558314950719) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 7748434233061047418900) (lf 16846315739) (lf 16846315739)) (lf 878301994438541356))) (node (node (node (lf 13356032135) (lf 774698303697911824) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177395601554) (lf 9298113868637915480104) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925315) (lf 14965833776) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 8560090982201348735014) (lf 3490079) (lf 3490079))) (node (node (lf 5570256915) (lf 8264979093723850162192) (lf 5570256915) (lf 5570256915)) (node (lf 11953940565910645915652) (lf 8855274920576303972398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 6124985639985762959368) (lf 7181262891) (lf 7181262891)) (node (lf 3211609) (lf 1098993765584617546) (lf 3211609) (lf 3211609))) (node (node (lf 10537361557) (lf 927837185984806936) (lf 10537361557) (lf 10537361557)) (node (lf 48933972369477) (lf 131955623329876) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461525) (lf 91266713174028) (lf 139104664461525) (lf 139104664461525)) (lf 1116999919636250640)) (node (node (lf 15637749897) (lf 6715398554930970476572) (lf 15637749897) (lf 15637749897)) (node (lf 123159866687700) (lf 1099000913752653832) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072821) (lf 9002956945263654748180) (lf 2072821) (lf 2072821)) (lf 878301994572759086)))) (node (node (node (node (lf 90119) (lf 927848738104918074) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 8043708243428550230044) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586269) (lf 1004393986301149204) (lf 14698586269) (lf 14698586269)) (node (lf 8658067553) (lf 108856349163556) (lf 8658067553) (lf 8658067553))) (node (node (lf 5033517067) (lf 7822122127965194256400) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 9150404810258172526636) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449944167) (lf 14965882948) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 97863783039024) (lf 3375413) (lf 3375413))) (node (node (lf 83418980732527781374738436) (lf 9150566924451595370512) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12175328513094792527882) (lf 9298167915131978907694) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 7969741112153366380552) (lf 16040943791) (lf 16040943791)) (lf 3342697)) (node (node (lf 2214830105) (lf 14362001432) (lf 2214830105) (lf 2214830105)) (node (lf 134704738771093) (lf 8265123242996786741326) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 134148204101644) (lf 16577650871) (lf 16577650871)) (lf 138546786885656))) (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 8043555127638289121320) (lf 96218744414351) (lf 96218744414351)) (node (lf 778327) (lf 6375735332) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 7248314404) (lf 3178765) (lf 3178765))) (node (node (lf 5301723143) (lf 6715389541134645952528) (lf 5301723143) (lf 5301723143)) (node (lf 16845856939) (lf 8265069181109560524844) (lf 16845856939) (lf 16845856939)) (node (lf 9076870068535266164902) (lf 115455096930378) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 127550597431344) (lf 3178821) (lf 3178821))) (node (node (lf 14429905047) (lf 1008892084880637976) (lf 14429905047) (lf 14429905047)) (node (lf 15101190289) (lf 9150666024534118629430) (lf 15101190289) (lf 15101190289)) (node (lf 7986896979) (lf 972852292208853000) (lf 7986896979) (lf 7986896979)) (lf 3424633)) (node (node (lf 30239724216359) (lf 1008923970718318616) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311441649815) (lf 9150593984532266614870) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712016089) (lf 7969759133148945661972) (lf 16712016089) (lf 16712016089)) (lf 878301994170105896))) (node (node (node (lf 2617319431) (lf 1117009268907638868) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672337) (lf 8264979106917989695528) (lf 62125695672337) (lf 62125695672337)) (node (lf 876611) (lf 122606687125542) (lf 876611) (lf 876611)) (node (lf 3522841) (lf 127550597431332) (lf 3522841) (lf 3522841))) (node (node (lf 82208726765350394861289480) (lf 9297942718657935556624) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 516151) (lf 6863008546213539004462) (lf 516151) (lf 516151)) (node (lf 136905372803241) (lf 127558314983528) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457359) (lf 7248363588) (lf 3457359) (lf 3457359))) (node (node (lf 85232590957988797898440714) (lf 11543085080) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 120410953392339) (lf 9298167921729048674362) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566579) (lf 93461307228172) (lf 8389566579) (lf 8389566579)) (lf 3506559)) (node (node (lf 57727112241189) (lf 92369446043676) (lf 57727112241189) (lf 57727112241189)) (node (lf 66526963769429) (lf 1004393985495842824) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 9002812830075578630164) (lf 16846119099) (lf 16846119099)) (lf 13087637548))) (node (node (node (lf 9739988966106397196292) (lf 9663873040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7852154917) (lf 9298167911833444024360) (lf 7852154917) (lf 7852154917)) (node (lf 1597603) (lf 122609640030256) (lf 1597603) (lf 1597603)) (node (lf 3227941) (lf 8560235097389424853030) (lf 3227941) (lf 3227941))) (node (node (lf 12013707411) (lf 113259361976336) (lf 12013707411) (lf 12013707411)) (node (lf 47834057990151) (lf 117659421818926) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 7748299118475156291592) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490139) (lf 1098997064119713880) (lf 3490139) (lf 3490139))) (node (node (lf 270351) (lf 1080959575597105176) (lf 270351) (lf 270351)) (node (lf 46734814781461) (lf 131955757547606) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498644) (lf 4563795980) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 95668450738200)) (node (node (lf 58827026571307) (lf 8043564128240474112028) (lf 58827026571307) (lf 58827026571307)) (node (lf 136354476007636) (lf 14965571596) (lf 136354476007636) (lf 136354476007636)) (node (lf 1056863) (lf 9003056024455457079316) (lf 1056863) (lf 1056863)) (lf 954858784151855150)))) (node (node (node (node (lf 1106053) (lf 1008913531397734458) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 8855446047466539712540) (lf 59926403964965) (lf 59926403964965)) (node (lf 16980386005) (lf 122605479165972) (lf 16980386005) (lf 16980386005)) (node (lf 3162371) (lf 127550328537124) (lf 3162371) (lf 3162371))) (node (node (lf 15944059559941) (lf 9150287701274697891856) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711606441) (lf 8264979109117012951084) (lf 16711606441) (lf 16711606441)) (node (lf 7449927751) (lf 122610042732612) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 7248314416) (lf 3359031) (lf 3359031))) (node (node (lf 954848892909928580) (lf 9298167898639304491024) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 43435743043599) (lf 102266795671606) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 801715503818473480) (lf 1974385) (lf 1974385)) (lf 3342701)) (node (node (lf 6509830169) (lf 16643981336) (lf 6509830169) (lf 6509830169)) (node (lf 48934106587207) (lf 9298167932724164952142) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 81368424153108) (lf 66528306077785) (lf 66528306077785)) (lf 878296495806578716))) (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (node (lf 96218677297294) (lf 9297933724652820332584) (lf 96218677297294) (lf 96218677297294)) (node (lf 1827031) (lf 14965833764) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 108858899480612) (lf 3375377) (lf 3375377))) (node (node (lf 11745239183) (lf 7895981161854204739600) (lf 11745239183) (lf 11745239183)) (node (lf 138001260044443) (lf 8855392013067104190508) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642341) (lf 127558314950730) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293509) (lf 1044932977064706098) (lf 3293509) (lf 3293509))) (node (node (lf 48929945329673) (lf 774711497837576216) (lf 48929945329673) (lf 48929945329673)) (node (lf 1974417) (lf 119859250413626) (lf 1974417) (lf 1974417)) (node (lf 16846332147) (lf 1098953083654324232) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 96218610196615) (lf 1008926169741606936) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076798002144061571270) (lf 9298240000213807661152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615723) (lf 891794094777827348) (lf 8389615723) (lf 8389615723)) (lf 954870334661230632))) (node (node (node (lf 9597689991) (lf 1135024766928781398) (lf 9597689991) (lf 9597689991)) (node (lf 11216124826914795094032) (lf 123156577386536) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1990885) (lf 1004421475300212774) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 801731996492890150) (lf 3440925) (lf 3440925))) (node (node (lf 10035244966473436856328) (lf 8043600150440423374864) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 74769206706184) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277139) (lf 1098993765584617540) (lf 3277139) (lf 3277139))) (node (node (lf 14698373275) (lf 981879282806915096) (lf 14698373275) (lf 14698373275)) (node (lf 133605361377491) (lf 117661569302606) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 108856349065228) (lf 8389566549) (lf 8389566549)) (lf 734172510832263184)) (node (node (lf 26940786647049) (lf 6420241642551826022428) (lf 26940786647049) (lf 26940786647049)) (node (lf 12691900407449987498068) (lf 122604673859592) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 70926889558125) (lf 1044916484390289428) (lf 70926889558125) (lf 70926889558125)) (lf 981891932693938220))) (node (node (node (lf 9740061028098951421956) (lf 981863889643962384) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 169332575715348) (lf 6715398563727063498796) (lf 169332575715348) (lf 169332575715348)) (node (lf 7852597349) (lf 14966161456) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 972870983906361386) (lf 3211559) (lf 3211559))) (node (node (lf 12013756563) (lf 123154966773776) (lf 12013756563) (lf 12013756563)) (node (lf 12027736550504384708614) (lf 136351119769646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429734148749317144620) (lf 747672307484622856) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440993)) (node (node (lf 221199) (lf 12214255640) (lf 221199) (lf 221199)) (node (lf 64327403610133) (lf 131956025983066) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 134148203610124) (lf 8121147479) (lf 8121147479)) (lf 286744)) (node (node (lf 129204361732267) (lf 100066027552796) (lf 129204361732267) (lf 129204361732267)) (node (lf 12765570287405265141786) (lf 14965833740) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 974959) (lf 91264028819492) (lf 974959) (lf 974959)) (lf 1008913530592428078)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 9298239962830412316700) (lf 59926672416781) (lf 59926672416781)) (node (lf 16980385949) (lf 1004418175557320724) (lf 16980385949) (lf 16980385949)) (node (lf 3285391) (lf 891810587452260388) (lf 3285391) (lf 3285391))) (node (node (lf 9887652997286160605194) (lf 92368640737296) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11584834533905444192282) (lf 113261241024556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16577798375) (lf 134148203995204) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 1098987168514752560) (lf 3522871) (lf 3522871))) (node (node (lf 116558702747780) (lf 756690501989793816) (lf 116558702747780) (lf 116558702747780)) (node (lf 16040714439) (lf 123157516910646) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186161) (lf 1044909887320358920) (lf 70926084186161) (lf 70926084186161)) (lf 3482023)) (node (node (lf 352291) (lf 1008919572671741976) (lf 352291) (lf 352291)) (node (lf 47834326425623) (lf 8265123246295321624660) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164312) (lf 1044916484390027284) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 954870333855924252))) (node (node (node (lf 2483134469) (lf 954876383787122766) (lf 2483134469) (lf 2483134469)) (node (lf 26941189365801) (lf 8855220874082240544808) (lf 26941189365801) (lf 26941189365801)) (node (lf 1585320401457315872) (lf 122609640030244) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490065) (lf 7248363556) (lf 3490065) (lf 3490065))) (node (node (lf 13892968591) (lf 9150359758868735950864) (lf 13892968591) (lf 13892968591)) (node (lf 12550774941) (lf 9150548925446248644652) (lf 12550774941) (lf 12550774941)) (node (lf 108807751488355205487820840) (lf 1004421478253002834) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293511) (lf 9002956961756329164850) (lf 3293511) (lf 3293511))) (node (node (lf 10330573011789929414664) (lf 963862685005709336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 50033618231379) (lf 138550948364346) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1044909887589253128) (lf 16577880243) (lf 16577880243)) (lf 3441021)) (node (node (lf 6715398561535624495238) (lf 1117015860944044056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9076798001593970114710) (lf 122606687084582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 81371108605972) (lf 16980599027) (lf 16980599027)) (lf 1116999921246863400))) (node (node (node (lf 11208351879) (lf 1117024657037197347) (lf 11208351879) (lf 11208351879)) (node (lf 7718002739) (lf 7896161319033439420456) (lf 7718002739) (lf 7718002739)) (node (lf 1990887) (lf 122606955561002) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 972868784883105830) (lf 3359007) (lf 3359007))) (node (node (lf 1812111379) (lf 9297978747454954586128) (lf 1812111379) (lf 1812111379)) (node (lf 1728707) (lf 102266258800686) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 1044909887320064008) (lf 8255283307) (lf 8255283307)) (node (lf 3539285) (lf 134148204101700) (lf 3539285) (lf 3539285))) (node (node (lf 10477894764999764770828) (lf 1135001672419213336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8929188018558074372242) (lf 138552290541646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 7248052236) (lf 139104664576213) (lf 139104664576213)) (lf 10939924496)) (node (node (lf 10920940888539839889416) (lf 8264916049926136627228) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 136903762043093) (lf 1004421473286946824) (lf 136903762043093) (lf 136903762043093)) (node (lf 1711438235534524524) (lf 9002902902068126203924) (lf 1711438235534524524) (lf 1711438235534524524)) (lf 1116987276527599660))) (node (node (node (lf 79174032212100) (lf 1134986279256260624) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503578662) (lf 8043564137036567134252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7315693637) (lf 1004418177570586674) (lf 7315693637) (lf 7315693637)) (node (lf 3424553) (lf 972870985248866346) (lf 3424553) (lf 3424553))) (node (node (lf 1220629) (lf 8265069165716397735952) (lf 1220629) (lf 1220629)) (node (lf 963883583311200390) (lf 7896161322331974303790) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 74771757039624) (lf 1957999) (lf 1957999)) (lf 3539297)) (node (node (lf 778263) (lf 1135007169977434136) (lf 778263) (lf 778263)) (node (lf 14564368595) (lf 136354475212896) (lf 14564368595) (lf 14564368595)) (node (lf 113038991888536552793096246) (lf 7248314380) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 117658683621400)) (node (node (lf 102816082649227) (lf 8855274910680699322396) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698569883) (lf 118753631862796) (lf 14698569883) (lf 14698569883)) (node (lf 2056439) (lf 91266713174052) (lf 2056439) (lf 2056439)) (lf 954870335600754742))))) (node (node (node (node (node (lf 90117) (lf 1116999922186387510) (lf 90117) (lf 90117)) (node (lf 8633913990596238000266) (lf 131951865233436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1843419) (lf 134155384815628) (lf 1843419) (lf 1843419)) (node (lf 137455464202462) (lf 93465736462372) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 2885787659) (lf 6862891436130552741904) (lf 2885787659) (lf 2885787659)) (node (lf 16577388723) (lf 100067101294636) (lf 16577388723) (lf 16577388723)) (node (lf 16443580645) (lf 1099000916571226162) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 97861501337648) (lf 3211569) (lf 3211569))) (node (node (lf 5704458261) (lf 8265105194513416765456) (lf 5704458261) (lf 5704458261)) (node (lf 50033081278475) (lf 8265123225404600696878) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 747672308155727880) (lf 16175194343) (lf 16175194343)) (lf 3178857)) (node (node (lf 1237135) (lf 1116994970222805016) (lf 1237135) (lf 1237135)) (node (lf 134704470319253) (lf 8043735292514105196622) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 118754504278028) (lf 16577880279) (lf 16577880279)) (lf 136347495194648))) (node (node (node (lf 1204363) (lf 14631329882) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 7600833269868454576168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1826911) (lf 1099000914557960212) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 115454224400420) (lf 3211529) (lf 3211529))) (node (node (lf 3154255887) (lf 9150341744470226436112) (lf 3154255887) (lf 3154255887)) (node (lf 12550824091) (lf 131952938975276) (lf 12550824091) (lf 12550824091)) (node (lf 16577781959) (lf 1044957722384859206) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 1044953867785797680) (lf 3522875) (lf 3522875))) (node (node (lf 5838921751) (lf 954848888546885656) (lf 5838921751) (lf 5838921751)) (node (lf 1974479) (lf 8855446061760190873654) (lf 1974479) (lf 1974479)) (node (lf 16175186152) (lf 8560090965708674318344) (lf 16175186152) (lf 16175186152)) (lf 3252619)) (node (node (lf 3020234789) (lf 1080980466318344216) (lf 3020234789) (lf 3020234789)) (node (lf 135804250415315) (lf 8265123247394833252438) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130777) (lf 8560036929110215540756) (lf 16712130777) (lf 16712130777)) (lf 1135014318951071772))) (node (node (node (lf 10000343173) (lf 963886881576763476) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688721) (lf 8264961092519480180776) (lf 62125695688721) (lf 62125695688721)) (node (lf 876645) (lf 134155384815652) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 1044953867785797668) (lf 3424537) (lf 3424537))) (node (node (lf 18143082815497) (lf 8264925050528321617936) (lf 18143082815497) (lf 18143082815497)) (node (lf 2072733) (lf 9150666019036560490540) (lf 2072733) (lf 2072733)) (node (lf 136905372803301) (lf 122610042896472) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342667) (lf 1098976173398786098) (lf 3342667) (lf 3342667))) (node (node (lf 3959660571) (lf 783720896249823256) (lf 3959660571) (lf 3959660571)) (node (lf 102158438002440724053245970) (lf 9150566947541339553850) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 81371108376588) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 1384489) (lf 6346436651858344083484) (lf 1384489) (lf 1384489)) (node (lf 66526963769431) (lf 122604673400840) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 7969795161945964691476) (lf 16846315707) (lf 16846315707)) (lf 11543085091))) (node (node (node (lf 1122313) (lf 783705503086870544) (lf 1122313) (lf 1122313)) (node (lf 1089973376418857106) (lf 8265105207707556298792) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925283) (lf 122608834625584) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 9002812839971183280166) (lf 3522847) (lf 3522847))) (node (node (lf 5570453523) (lf 8855274904083629555728) (lf 5570453523) (lf 5570453523)) (node (lf 11953940565910645915652) (lf 9150422825756193669166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 666607514862911496) (lf 16040943787) (lf 16040943787)) (node (lf 3277145) (lf 1098997064119550026) (lf 3277145) (lf 3277145))) (node (node (lf 1286299) (lf 954858784151683096) (lf 1286299) (lf 1286299)) (node (lf 64327403610195) (lf 136353669906516) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618513108) (lf 93461709930508) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107212852920344)) (node (node (lf 127554691580040) (lf 6862972507520915324956) (lf 127554691580040) (lf 127554691580040)) (node (lf 1117015867454570708) (lf 81370235961356) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1056891) (lf 8560262109091584475156) (lf 1056891) (lf 1056891)) (lf 11678277678)))) (node (node (node (node (lf 155655) (lf 954870335869190202) (lf 155655) (lf 155655)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 2072795) (lf 1004396185324437524) (lf 2072795) (lf 2072795)) (node (lf 8658034801) (lf 4966449188) (lf 8658034801) (lf 8658034801))) (node (node (lf 11476787339) (lf 8043483056850111528976) (lf 11476787339) (lf 11476787339)) (node (lf 1107986125593821334) (lf 9297978762848117375020) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7986815079) (lf 115455096930372) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 1098976173398310960) (lf 3391797) (lf 3391797))) (node (node (lf 117108525670547) (lf 9298140877041540218896) (lf 117108525670547) (lf 117108525670547)) (node (lf 12175328519691862294538) (lf 9150666020136072118318) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 8560036922513145774088) (lf 16040911023) (lf 16040911023)) (lf 3178861)) (node (node (lf 2214830097) (lf 14630469656) (lf 2214830097) (lf 2214830097)) (node (lf 16443416725) (lf 9298140911126400680014) (lf 16443416725) (lf 16443416725)) (node (lf 9150697582724241866934) (lf 747678904554389524) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 138546787147800))) (node (node (node (lf 7158066364012550996100) (lf 16107044931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 8264916056523206393896) (lf 131403384971431) (lf 131403384971431)) (node (lf 778319) (lf 14965669924) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 134148203773988) (lf 3244301) (lf 3244301))) (node (node (lf 5301985295) (lf 6862963493724590800912) (lf 5301985295) (lf 5301985295)) (node (lf 16845856923) (lf 9150512896649229615148) (lf 16845856923) (lf 16845856923)) (node (lf 1908841) (lf 122609640030282) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 1099005860212703280) (lf 3195205) (lf 3195205))) (node (node (lf 963870385950048390) (lf 1080949679992307736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16174932113) (lf 9298239977124063477814) (lf 16174932113) (lf 16174932113)) (node (lf 8255332435) (lf 1044909887320522760) (lf 8255332435) (lf 8255332435)) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 1080981565829988376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 135804250415255) (lf 9298167937122211463254) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521933528) (lf 765693307761541140) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 878304193193394216))) (node (node (node (lf 4764803079) (lf 1135023667417153620) (lf 4764803079) (lf 4764803079)) (node (lf 62125695639569) (lf 116559507521576) (lf 62125695639569) (lf 62125695639569)) (node (lf 106994141370981130044981282) (lf 1004411579695415334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244315) (lf 1099005860212703268) (lf 3244315) (lf 3244315))) (node (node (lf 10035244958226898321416) (lf 6863008529720864587792) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 516143) (lf 100067235512366) (lf 516143) (lf 516143)) (node (lf 1117024664621465828) (lf 1099005867393450088) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490127) (lf 134148203823172) (lf 3490127) (lf 3490127))) (node (node (lf 14698127515) (lf 927836086473162776) (lf 14698127515) (lf 14698127515)) (node (lf 133605092925651) (lf 9150666026733141884986) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 3221520396) (lf 68727597867093) (lf 68727597867093)) (lf 3539327)) (node (node (lf 26940786663433) (lf 7822176177757792567324) (lf 26940786663433) (lf 26940786663433)) (node (lf 53332287332377) (lf 74771018940424) (lf 53332287332377) (lf 53332287332377)) (node (lf 9298289549712696230074) (lf 81368827068436) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927848737165393964))) (node (node (node (lf 9740061023700435124228) (lf 927820693310210064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852154901) (lf 9150666016837537234984) (lf 7852154901) (lf 7852154901)) (node (lf 8929278100447367282850) (lf 122610042732592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 8560262118987189125158) (lf 3309861) (lf 3309861))) (node (node (lf 14161191059) (lf 116557896908816) (lf 14161191059) (lf 14161191059)) (node (lf 12027736550504854511682) (lf 119858445107246) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930661) (lf 7969660047360073564168) (lf 68727060930661) (lf 68727060930661)) (lf 3318163)) (node (node (lf 516129) (lf 1116988373152940056) (lf 516129) (lf 516129)) (node (lf 64327135158293) (lf 136353804124246) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 118753161773068) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 107214061027352)) (node (node (lf 90068884478223274941366282) (lf 8264925057125391384604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794139) (lf 122606686879756) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 1098959680724369428) (lf 1007735) (lf 1007735)) (lf 954870335063883822)))) (node (node (node (node (lf 1138821) (lf 1116999922454822970) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 9150593952646429409308) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101239453) (lf 1004411578487455764) (lf 15101239453) (lf 15101239453)) (node (lf 3187075) (lf 7248150564) (lf 3187075) (lf 3187075))) (node (node (lf 24740957921293) (lf 9297861653864642740240) (lf 24740957921293) (lf 24740957921293)) (node (lf 2039977) (lf 8855274919476792344620) (lf 2039977) (lf 2039977)) (node (lf 7986798663) (lf 127558314950724) (lf 7986798663) (lf 7986798663)) (node (lf 3408183) (lf 134148203774000) (lf 3408183) (lf 3408183))) (node (node (lf 116558702747794) (lf 9150666003643397701648) (lf 116558702747794) (lf 116558702747794)) (node (lf 61028197556239) (lf 7822257256844736544822) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 74771354484744) (lf 62129856946281) (lf 62129856946281)) (lf 3285391)) (node (node (lf 6509830161) (lf 16912449560) (lf 6509830161) (lf 6509830161)) (node (lf 65426915254355) (lf 8265105231896812109908) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926621024345) (lf 891794094777729044) (lf 70926621024345) (lf 70926621024345)) (lf 878301993364799516))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (node (lf 130853629149350) (lf 95668786282536) (lf 130853629149350) (lf 130853629149350)) (node (lf 1827023) (lf 122608834625572) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 1098987168514752548) (lf 3408145) (lf 3408145))) (node (node (lf 13892722831) (lf 8043555114444149587984) (lf 13892722831) (lf 13892722831)) (node (lf 1532077) (lf 9150539918246993887276) (lf 1532077) (lf 1532077)) (node (lf 66527500738601) (lf 7248535626) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342661) (lf 97863783186482) (lf 3342661) (lf 3342661))) (node (node (lf 48930482233353) (lf 783718697226534936) (lf 48930482233353) (lf 48930482233353)) (node (lf 16175079569) (lf 123157785346106) (lf 16175079569) (lf 16175079569)) (node (lf 16443662547) (lf 7969939270536971042824) (lf 16443662547) (lf 16443662547)) (lf 3375485)) (node (node (lf 127005338443943) (lf 1117012562409111576) (lf 127005338443943) (lf 127005338443943)) (node (lf 8191327264458147414166) (lf 9298276029010826690656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 945837291111579668) (lf 8389615707) (lf 8389615707)) (lf 963877533915988008))) (node (node (node (lf 10134560903) (lf 1008926176385433690) (lf 10134560903) (lf 10134560903)) (node (lf 11216124826914660876304) (lf 131952670539816) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1876163) (lf 1044957720237375526) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 91264028901414) (lf 3473693) (lf 3473693))) (node (node (lf 9731956873) (lf 8264961079325340647440) (lf 9731956873) (lf 9731956873)) (node (lf 614467) (lf 8855256906177794457646) (lf 614467) (lf 614467)) (node (lf 1117024664621465768) (lf 74770012012552) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3293523) (lf 118754504278084) (lf 3293523) (lf 3293523))) (node (node (lf 8043618171440365453450) (lf 1008900880973791256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 133605092909203) (lf 123159127523406) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389332) (lf 4966350860) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878287698908119056)) (node (node (lf 57727649128485) (lf 6715389547731715719196) (lf 57727649128485) (lf 57727649128485)) (node (lf 12691900403601495457816) (lf 1004411577682149384) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 14020102025499227619436) (lf 81371108769812) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1008900885470511148))) (node (node (node (lf 92918464454791) (lf 1008885487810838544) (lf 92918464454791) (lf 92918464454791)) (node (lf 169332575600660) (lf 6862972516317008347180) (lf 169332575600660) (lf 169332575600660)) (node (lf 7047258181) (lf 134155384815664) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 93465736511530) (lf 3227943) (lf 3227943))) (node (node (lf 14161240211) (lf 131951059927056) (lf 14161240211) (lf 14161240211)) (node (lf 98531217821735768159698950) (lf 138550143057966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314407980) (lf 74770012209160) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3473761)) (node (node (lf 778267) (lf 1008906378532012056) (lf 778267) (lf 778267)) (node (lf 64327135043605) (lf 136354072559706) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 97863783038988) (lf 8121147447) (lf 8121147447)) (lf 1597464)) (node (node (lf 102815948431499) (lf 7822239228152575868956) (lf 102815948431499) (lf 102815948431499)) (node (lf 12765696389844703002650) (lf 122608834625548) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 974943) (lf 91264431472676) (lf 974943) (lf 974943)) (lf 878304194132918326)))) (node (node (node (node (lf 1138823) (lf 14227767363) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 6420241649148895789096) (lf 59926403915789) (lf 59926403915789)) (node (lf 2072789) (lf 1004421474092253204) (lf 2072789) (lf 2072789)) (node (lf 3318163) (lf 972875381952888868) (lf 3318163) (lf 3318163))) (node (node (lf 9887652997285959254020) (lf 7822176171160722800656) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11585104751532957909034) (lf 116559775957036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638257863) (lf 134155384815684) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 118753161986096) (lf 3359035) (lf 3359035))) (node (node (lf 1237015) (lf 774704900767711256) (lf 1237015) (lf 1237015)) (node (lf 13893165199) (lf 131953610063926) (lf 13893165199) (lf 13893165199)) (node (lf 111225898279995991999184944) (lf 74774038839304) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3506545)) (node (node (lf 417827) (lf 1117005965339246616) (lf 417827) (lf 417827)) (node (lf 65426780905495) (lf 8855446078252865290324) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259417176) (lf 81371108507668) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 963877533110681628))) (node (node (node (lf 4630618117) (lf 981897981551394894) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365777) (lf 9150368779262130241576) (lf 26941189365777) (lf 26941189365777)) (node (lf 12987084341976450662432) (lf 122610042732580) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3522833) (lf 972892974139195428) (lf 3522833) (lf 3522833))) (node (node (lf 1187857) (lf 9297933711458680799248) (lf 1187857) (lf 1187857)) (node (lf 16980074669) (lf 9150566939844758159404) (lf 16980074669) (lf 16980074669)) (node (lf 13282160193960349040680) (lf 1044957723190165586) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342663) (lf 8560262125584258891826) (lf 3342663) (lf 3342663))) (node (node (lf 10330573015638421454856) (lf 1008898681950502936) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 63228026200147) (lf 9150512904345811009594) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 9003056017858387312648) (lf 16846315731) (lf 16846315731)) (lf 3473789)) (node (node (lf 8486322024707362447522) (lf 1135030259721961496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1777753) (lf 122607492390962) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 1098959680723877908) (lf 16980599019) (lf 16980599019)) (lf 1135014319756378152))) (node (node (node (lf 13355835527) (lf 1135043458626453624) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 8265096200508301541416) (lf 133603213631667) (lf 133603213631667)) (node (lf 1892547) (lf 1004418177033715754) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 1044926379994775590) (lf 3408159) (lf 3408159))) (node (node (lf 3422724115) (lf 102264245534736) (lf 3422724115) (lf 3422724115)) (node (lf 1459221260487139394) (lf 7822257252446690033710) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742795) (lf 74774038544392) (lf 7315742795) (lf 7315742795)) (node (lf 3359063) (lf 7969939304621831503942) (lf 3359063) (lf 3359063))) (node (node (lf 1279039888305635348) (lf 819750793317302296) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8929206032956583854226) (lf 117661971955796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 134148203511820) (lf 139104933028069) (lf 139104933028069)) (lf 13087408144)) (node (node (lf 11342766217) (lf 8855211860285916020764) (lf 11342766217) (lf 11342766217)) (node (lf 136904298930391) (lf 1044957718224109576) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599029) (lf 1098959680724090900) (lf 16980599029) (lf 16980599029)) (lf 1116999921515298860))) (node (node (node (lf 92368171745412) (lf 6198808649475800924176) (lf 92368171745412) (lf 92368171745412)) (node (lf 11437512784544503578646) (lf 8264925065921484406828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693605) (lf 1004421476105519154) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 9002983978956046925866) (lf 3162411) (lf 3162411))) (node (node (lf 1946329107) (lf 9150512881256066826256) (lf 1946329107) (lf 1946329107)) (node (lf 1035941177349128326) (lf 8265096203806836424750) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 972852292208590856) (lf 7584211023) (lf 7584211023)) (lf 3162467)) (node (node (lf 86441664369572614215221262) (lf 12482723864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 134704738771155) (lf 138553498501216) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130803) (lf 134148203773964) (lf 16712130803) (lf 16712130803)) (lf 117660831105048)) (node (node (lf 129205167055019) (lf 116558702215196) (lf 129205167055019) (lf 129205167055019)) (node (lf 16846119067) (lf 122610042732556) (lf 16846119067) (lf 16846119067)) (node (lf 2056431) (lf 1098969576328445988) (lf 2056431) (lf 2056431)) (lf 963877534855512118))))) (node (node (node (node (node (lf 286725) (lf 1135014320695902262) (lf 286725) (lf 286725)) (node (lf 8633913991695749628042) (lf 136349911810076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794261) (lf 81370236092436) (lf 1794261) (lf 1794261)) (node (lf 8658067577) (lf 97859890708516) (lf 8658067577) (lf 8658067577))) (node (node (lf 5033271307) (lf 85771570872336) (lf 5033271307) (lf 5033271307)) (node (lf 12282290327) (lf 7822239236948668891180) (lf 12282290327) (lf 12282290327)) (node (lf 16376463589) (lf 122608834625604) (lf 16376463589) (lf 16376463589)) (node (lf 3244337) (lf 972875381952888880) (lf 3244337) (lf 3244337))) (node (node (lf 1946329093) (lf 9150548910053085855760) (lf 1946329093) (lf 1946329093)) (node (lf 12175328519692063694914) (lf 8855446057362144362542) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 6567788562548890320904) (lf 16175194319) (lf 16175194319)) (lf 3211625)) (node (node (lf 1826959) (lf 13825064984) (lf 1826959) (lf 1826959)) (node (lf 16443449557) (lf 8265096221399022469198) (lf 16443449557) (lf 16443449557)) (node (lf 16577781975) (lf 1098997064119549964) (lf 16577781975) (lf 16577781975)) (lf 136347495456792))) (node (node (node (lf 1597579) (lf 15033720928) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 7822194198753371848744) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 794719) (lf 122606686879780) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 118753161936932) (lf 3293449) (lf 3293449))) (node (node (lf 5301739535) (lf 9297915697060171284496) (lf 5301739535) (lf 5301739535)) (node (lf 16845856947) (lf 136350985551916) (lf 16845856947) (lf 16845856947)) (node (lf 16577781927) (lf 122608834936902) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 118754504278064) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 963856087935844376) (lf 14429642899) (lf 14429642899)) (node (lf 1695889) (lf 9150593966940080570422) (lf 1695889) (lf 1695889)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251)) (lf 3309943)) (node (node (lf 88255274378863047984037892) (lf 1117009263874179096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311441748119) (lf 9150566962934502342742) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114409) (lf 9002758786880050085908) (lf 16712114409) (lf 16712114409)) (lf 774711505823563816))) (node (node (node (lf 9933226117) (lf 1008922877850550356) (lf 9933226117) (lf 9933226117)) (node (lf 26941055115281) (lf 102265856147496) (lf 26941055115281) (lf 26941055115281)) (node (lf 876647) (lf 122606686961702) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 118754504278052) (lf 3473689) (lf 3473689))) (node (node (lf 26939175837705) (lf 8855220860888101011472) (lf 26939175837705) (lf 26939175837705)) (node (lf 138550948757660) (lf 9298239971626505338924) (lf 138550948757660) (lf 138550948757660)) (node (lf 132506789388457) (lf 1098997064119550015) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359055) (lf 972886377069330500) (lf 3359055) (lf 3359055))) (node (node (lf 6107144219) (lf 819749693805658136) (lf 6107144219) (lf 6107144219)) (node (lf 102158438020455122562727954) (lf 8855446063959214129210) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867123) (lf 1098959680723648524) (lf 68727597867123) (lf 68727597867123)) (lf 3408255)) (node (node (lf 26940786663461) (lf 6420223628153316507676) (lf 26940786663461) (lf 26940786663461)) (node (lf 53332287348761) (lf 1004384089891045384) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 8560090972305744085012) (lf 16846250203) (lf 16846250203)) (lf 11544059948))) (node (node (node (lf 13745036271623) (lf 819734300642705424) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929061901273685835922) (lf 8855446054063609479208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990851) (lf 6375948336) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1044926379994939430) (lf 3178789) (lf 3178789))) (node (node (lf 10134659219) (lf 9150422809263519252496) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 6567707497755597504520) (lf 16846250155) (lf 16846250155)) (node (lf 3359067) (lf 972892975481421906) (lf 3359067) (lf 3359067))) (node (node (lf 1286293) (lf 981880382318559256) (lf 1286293) (lf 1286293)) (node (lf 48933972369429) (lf 138552693194836) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 93465736462348) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 94568939094040)) (node (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 136354006221012) (lf 122605478772748) (lf 136354006221012) (lf 136354006221012)) (node (lf 1056887) (lf 972858890620960788) (lf 1056887) (lf 1056887)) (lf 13087653934)))) (node (node (node (node (lf 286727) (lf 963877535123947578) (lf 286727) (lf 286727)) (node (lf 59926672416811) (lf 9298113862040845713436) (lf 59926672416811) (lf 59926672416811)) (node (lf 1794205) (lf 122605479002132) (lf 1794205) (lf 1794205)) (node (lf 8658034785) (lf 115454224236580) (lf 8658034785) (lf 8658034785))) (node (node (lf 11476885643) (lf 8264843985735028801552) (lf 11476885643) (lf 11476885643)) (node (lf 1499305) (lf 102266124582956) (lf 1499305) (lf 1499305)) (node (lf 7047274567) (lf 122609640030276) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 118753161936944) (lf 3424565) (lf 3424565))) (node (node (lf 117108525670533) (lf 8855446040869469945872) (lf 117108525670533) (lf 117108525670533)) (node (lf 1695823) (lf 9298239972726016966702) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 747672312182259720) (lf 16040714415) (lf 16040714415)) (lf 3244397)) (node (node (lf 6509830173) (lf 15033171992) (lf 6509830173) (lf 6509830173)) (node (lf 1098997070630109332) (lf 8855446074954330406990) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2039929) (lf 765693303332306964) (lf 2039929) (lf 2039929)) (lf 138551552344088))) (node (node (node (lf 1089541) (lf 16643981347) (lf 1089541) (lf 1089541)) (node (lf 131403384971407) (lf 8855211866882985787432) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843423) (lf 122607492284452) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 972886377069330468) (lf 3293453) (lf 3293453))) (node (node (lf 9731956875) (lf 94567664025616) (lf 9731956875) (lf 9731956875)) (node (lf 102816351084699) (lf 7896161321232462676012) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642343) (lf 118753631862858) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227973) (lf 134148204101680) (lf 3227973) (lf 3227973))) (node (node (lf 48929945346069) (lf 1116978477548142616) (lf 48929945346069) (lf 48929945346069)) (node (lf 1974497) (lf 116560715481146) (lf 1974497) (lf 1974497)) (node (lf 7718199347) (lf 1098953083654275080) (lf 7718199347) (lf 7718199347)) (lf 3506553)) (node (node (lf 88859811084653856798556166) (lf 1117010363385823256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804116164807) (lf 9150593986731289870426) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 801722100888240148) (lf 2056315) (lf 2056315)) (lf 13087604776))) (node (node (node (lf 4764917767) (lf 981902379597906006) (lf 4764917767) (lf 4764917767)) (node (lf 11215841098488869093392) (lf 117659019165736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1892581) (lf 122606687174694) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 134148204101668) (lf 3375389) (lf 3375389))) (node (node (lf 10035244966473436872716) (lf 100065222246416) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1597507) (lf 7822239238048180518958) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063144) (lf 134148204101727) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539279) (lf 972892974139195460) (lf 3539279) (lf 3539279))) (node (node (lf 14698111123) (lf 954857684640038936) (lf 14698111123) (lf 14698111123)) (node (lf 118211795902611) (lf 9298239979323086733370) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389599349) (lf 97859890610188) (lf 8389599349) (lf 8389599349)) (lf 89619861536784)) (node (node (lf 57727649128487) (lf 8264898035527627112476) (lf 57727649128487) (lf 57727649128487)) (node (lf 66526426865689) (lf 74773166424072) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 945837291111743508) (lf 2072701) (lf 2072701)) (lf 954870334929666092))) (node (node (node (lf 9740061028098481635332) (lf 954842291477086224) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7852040213) (lf 9298239969427482083368) (lf 7852040213) (lf 7852040213)) (node (lf 1876069) (lf 127558314950704) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 1044926380263669798) (lf 3326245) (lf 3326245))) (node (node (lf 12013723795) (lf 117657408552976) (lf 12013723795) (lf 12013723795)) (node (lf 12027664488512300269574) (lf 123156980039726) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 8559955857719852957704) (lf 68727060930605) (lf 68727060930605)) (lf 3375457)) (node (node (lf 778273) (lf 1135002771930857496) (lf 778273) (lf 778273)) (node (lf 64327403610181) (lf 138552827412566) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982748884) (lf 127550328537100) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 107214597963800)) (node (node (lf 90068884532266470469812234) (lf 8855220867485170778140) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033349713947) (lf 122607492284428) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007727) (lf 91262686642212) (lf 1007727) (lf 1007727)) (lf 963877534318641198)))) (node (node (node (node (lf 1204357) (lf 1135014320964337722) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 9298167905236374257692) (lf 26941055082509) (lf 26941055082509)) (node (lf 2072801) (lf 81370236403732) (lf 2072801) (lf 2072801)) (node (lf 3219847) (lf 134148203610148) (lf 3219847) (lf 3219847))) (node (node (lf 9887580933094851559428) (lf 6346436645261274316816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16644489384) (lf 9150422824656682041388) (lf 16644489384) (lf 16644489384)) (node (lf 6912794663) (lf 7248535620) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 972886377069330480) (lf 3424567) (lf 3424567))) (node (node (lf 116558232961156) (lf 9298239956233342550032) (lf 116558232961156) (lf 116558232961156)) (node (lf 12322920488879339945998) (lf 116560447045686) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946225) (lf 74771757137928) (lf 62129856946225) (lf 62129856946225)) (lf 3441009)) (node (node (lf 303139) (lf 954876376337989656) (lf 303139) (lf 303139)) (node (lf 48934106587159) (lf 8855401042256591503444) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710259515496) (lf 945837291111481364) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878304192388087836))) (node (node (node (lf 4630585349) (lf 16912449603) (lf 4630585349) (lf 4630585349)) (node (lf 130853629149326) (lf 7822203205952626606120) (lf 130853629149326) (lf 130853629149326)) (node (lf 1843297) (lf 6375948324) (lf 1843297) (lf 1843297)) (node (lf 3440913) (lf 118753161986084) (lf 3440913) (lf 3440913))) (node (node (lf 11745222795) (lf 8264916043329066860560) (lf 11745222795) (lf 11745222795)) (node (lf 1532061) (lf 9298113870836938735660) (lf 1532061) (lf 1532061)) (node (lf 66528037642281) (lf 134148203995210) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 1098976173398458418) (lf 3162439) (lf 3162439))) (node (node (lf 10330320810210796666888) (lf 11274616856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 131956429406352) (lf 131953878499386) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662515) (lf 8560262102494514708488) (lf 16443662515) (lf 16443662515)) (lf 3391869)) (node (node (lf 100617059360903) (lf 1135026961187029016) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798002144061571222) (lf 9298276037806919712880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 972858889278455828) (lf 8389615675) (lf 8389615675)) (lf 1008913530189774888))) (node (node (node (lf 11208302727) (lf 1080983770423492698) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 136350717116456) (lf 1466419) (lf 1466419)) (node (lf 1876131) (lf 122606687453222) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 891803990382477350) (lf 3490077) (lf 3490077))) (node (node (lf 9731948680) (lf 8855256889685120040976) (lf 9731948680) (lf 9731948680)) (node (lf 680003) (lf 9150404811357684154414) (lf 680003) (lf 680003)) (node (lf 1117024664621449384) (lf 801715503818178568) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391829) (lf 1098997064119550020) (lf 3391829) (lf 3391829))) (node (node (lf 1286173) (lf 1080958476085461016) (lf 1286173) (lf 1286173)) (node (lf 8929206034056162730178) (lf 131955220676686) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 118753161674764) (lf 139104933028083) (lf 139104933028083)) (lf 774708755769425936)) (node (node (lf 57727112224777) (lf 94568469331996) (lf 57727112224777) (lf 57727112224777)) (node (lf 12691900407449987481624) (lf 74773166637064) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1711438235534573684) (lf 1098959680724041748) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 1008913530458210348))) (node (node (node (lf 92918464454789) (lf 1080943082922508304) (lf 92918464454789) (lf 92918464454789)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 122607492431922) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 801734199408476202) (lf 3309863) (lf 3309863))) (node (node (lf 14161436819) (lf 136349106503696) (lf 14161436819) (lf 14161436819)) (node (lf 118211393151111) (lf 7822347324439237607470) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590572) (lf 801715503818375176) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490145)) (node (node (lf 188431) (lf 1080963973643681816) (lf 188431) (lf 188431)) (node (lf 12544308436063486623764) (lf 138553095848026) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 115454224400396) (lf 7986798647) (lf 7986798647)) (lf 113262784528408)) (node (node (lf 129205167038635) (lf 8855256896282189807644) (lf 129205167038635) (lf 129205167038635)) (node (lf 12765696389844702937114) (lf 6375948300) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 909375) (lf 972868784883023908) (lf 909375) (lf 909375)) (lf 13087719478)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (node (lf 1417386) (lf 6715389554328785485864) (lf 1417386) (lf 1417386)) (node (lf 1745053) (lf 1044957719029415956) (lf 1745053) (lf 1745053)) (node (lf 3326211) (lf 1044932977064558628) (lf 3326211) (lf 3326211))) (node (node (lf 9887652997286160605188) (lf 8043537100045640073232) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11585104751532957909018) (lf 117659287601196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638257831) (lf 108858027098182) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 134148203823152) (lf 3391803) (lf 3391803))) (node (node (lf 3691192343) (lf 783712100156669976) (lf 3691192343) (lf 3691192343)) (node (lf 16040714383) (lf 136351656640566) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242032) (lf 1098953083654111240) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3539313)) (node (node (lf 1368227) (lf 1135020364117164056) (lf 1368227) (lf 1368227)) (node (lf 103367511432038939215151126) (lf 9150593983432754987092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710125199448) (lf 1098959680723779604) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 1008913529384468508))) (node (node (node (lf 2483200005) (lf 1008919579315667022) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688749) (lf 9297942731852075089960) (lf 62125695688749) (lf 62125695688749)) (node (lf 1585337444088922144) (lf 127558314950692) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326229) (lf 1044950569250865188) (lf 3326229) (lf 3326229))) (node (node (lf 9346855575561) (lf 6715398548333900709904) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980074653) (lf 8855446056262632734764) (lf 16980074653) (lf 16980074653)) (node (lf 13282196222757368004648) (lf 122609640243282) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162443) (lf 972875383295377458) (lf 3162443) (lf 3162443))) (node (node (lf 10330573015638421438472) (lf 1080956277062172696) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 63228026216531) (lf 8855392020763685584954) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 81366276538380) (lf 16846315699) (lf 16846315699)) (lf 3506557)) (node (node (lf 8486285992611741450374) (lf 1117024657037197336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53332287348821) (lf 122609640030271) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599003) (lf 801722102096216084) (lf 16980599003) (lf 16980599003)) (lf 783720904101576748))) (node (node (node (lf 11208417415) (lf 702640708586242064) (lf 11208417415) (lf 11208417415)) (node (lf 837769598262853778) (lf 8855392010868080934952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892515) (lf 122607492284464) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 91266713255974) (lf 3440927) (lf 3440927))) (node (node (lf 5570207763) (lf 7822257235954015617040) (lf 5570207763) (lf 5570207763)) (node (lf 1459212463387459588) (lf 8043618181331607306286) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742763) (lf 1098953083653816328) (lf 7315742763) (lf 7315742763)) (node (lf 3408215) (lf 9002956972751445442630) (lf 3408215) (lf 3408215))) (node (node (lf 1279039888305635340) (lf 837765192095219736) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8929206034056095482002) (lf 119860995244116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 891803990382395404) (lf 139104933028053) (lf 139104933028053)) (lf 954870333050617872)) (node (node (lf 15637749927) (lf 9150359765465805717532) (lf 15637749927) (lf 15637749927)) (node (lf 136904298930389) (lf 122604674187272) (lf 136904298930389) (lf 136904298930389)) (node (lf 16980599029) (lf 7969939277134040809492) (lf 16980599029) (lf 16980599029)) (lf 1135001675037114412))) (node (node (node (lf 92368641532038) (lf 6346382602065745772560) (lf 92368641532038) (lf 92368641532038)) (node (lf 11437512784544503480342) (lf 9150368781461153497132) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852564549) (lf 1044957721042681906) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 1044928579286925354) (lf 3326251) (lf 3326251))) (node (node (lf 1946361877) (lf 8265096187314162008080) (lf 1946361877) (lf 1946361877)) (node (lf 1035945575395639430) (lf 8855392014166615818286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1044909887320260616) (lf 7584210991) (lf 7584210991)) (lf 3195235)) (node (node (lf 1269911) (lf 927843783054671896) (lf 1269911) (lf 1269911)) (node (lf 119311307530389) (lf 136355548954736) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 108858899480588) (lf 16712130791) (lf 16712130791)) (lf 119859854393368)) (node (node (lf 6862972516324592599178) (lf 117658213859356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 138003407855771) (lf 127558314950668) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 93461709930532) (lf 2023663) (lf 2023663)) (lf 981891933365026870))))) (node (node (node (node (node (lf 548869) (lf 13087752250) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 138548935098396) (lf 1417261) (lf 1417261)) (node (lf 16980336853) (lf 122605478903828) (lf 16980336853) (lf 16980336853)) (node (lf 8658067569) (lf 4563796004) (lf 8658067569) (lf 8658067569))) (node (node (lf 5033385995) (lf 7600761199080276983824) (lf 5033385995) (lf 5033385995)) (node (lf 16577388711) (lf 8264961094718503436332) (lf 16577388711) (lf 16577388711)) (node (lf 1892455) (lf 6375948356) (lf 1892455) (lf 1892455)) (node (lf 3326257) (lf 1044932977064558640) (lf 3326257) (lf 3326257))) (node (node (lf 5704491029) (lf 8265123208911926280208) (lf 5704491029) (lf 5704491029)) (node (lf 12175256455500754599946) (lf 9150593962542034059310) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 747672309497905160) (lf 16175194287) (lf 16175194287)) (lf 3309929)) (node (node (lf 122056126677134) (lf 14227767320) (lf 122056126677134) (lf 122056126677134)) (node (lf 14564368533) (lf 9150539936938691559502) (lf 14564368533) (lf 14564368533)) (node (lf 16577781943) (lf 127550597431308) (lf 16577781943) (lf 16577781943)) (lf 136352529055768))) (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 7895981175048344272936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 778331) (lf 4228251684) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 127550328700964) (lf 3326217) (lf 3326217))) (node (node (lf 5301723147) (lf 6420241635954756255760) (lf 5301723147) (lf 5301723147)) (node (lf 12550758555) (lf 138550008840236) (lf 12550758555) (lf 12550758555)) (node (lf 15503777959) (lf 1099000917913403462) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 1098997064119550000) (lf 3547567) (lf 3547567))) (node (node (lf 14429642887) (lf 981870486713761816) (lf 14429642887) (lf 14429642887)) (node (lf 16175079631) (lf 9298167919530025418806) (lf 16175079631) (lf 16175079631)) (node (lf 7852679219) (lf 945830694041976840) (lf 7852679219) (lf 7852679219)) (lf 3375481)) (node (node (lf 1368103) (lf 1135023662652096536) (lf 1368103) (lf 1368103)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114393) (lf 765693303735009300) (lf 16712114393) (lf 16712114393)) (lf 878296496611885096))) (node (node (node (lf 1105927) (lf 1080980471888609364) (lf 1105927) (lf 1105927)) (node (lf 62125695672361) (lf 7822257249148155150376) (lf 62125695672361) (lf 62125695672361)) (node (lf 942183) (lf 1004400584578973734) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 1098997064119549988) (lf 3490073) (lf 3490073))) (node (node (lf 26940249612301) (lf 9150368766067990708240) (lf 26940249612301) (lf 26940249612301)) (node (lf 516155) (lf 9298276000423524368428) (lf 516155) (lf 516155)) (node (lf 136904835899561) (lf 1099000919121363032) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440975) (lf 118753161986116) (lf 3440975) (lf 3440975))) (node (node (lf 6107389979) (lf 837764092583575576) (lf 6107389979) (lf 6107389979)) (node (lf 102158438020456222074355730) (lf 9150593969139103825978) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131123) (lf 91262015537164) (lf 8121131123) (lf 8121131123)) (lf 3441023)) (node (node (lf 22542605918217) (lf 6862945485923151052828) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526426882073) (lf 122604673597448) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250171) (lf 801722104780570644) (lf 16846250171) (lf 16846250171)) (lf 11543273516))) (node (node (node (lf 22541666230281) (lf 837748699420622864) (lf 22541666230281) (lf 22541666230281)) (node (lf 3422855189) (lf 9150593959243499175976) (lf 3422855189) (lf 3422855189)) (node (lf 1990819) (lf 14965882928) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 1044926379994988582) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 9297996761853464100880) (lf 10403094675) (lf 10403094675)) (node (lf 56630687948871) (lf 116559910174766) (lf 56630687948871) (lf 56630687948871)) (node (lf 137454927306922) (lf 666607516205088776) (lf 137454927306922) (lf 137454927306922)) (node (lf 3391835) (lf 9002984000946279481426) (lf 3391835) (lf 3391835))) (node (node (lf 270359) (lf 1008901980485435416) (lf 270359) (lf 270359)) (node (lf 64327135158341) (lf 123159664394326) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863572) (lf 97859890708492) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 107213926793240)) (node (node (lf 32438747504683) (lf 7822203199355556839452) (lf 32438747504683) (lf 32438747504683)) (node (lf 136354476007638) (lf 6375637004) (lf 136354476007638) (lf 136354476007638)) (node (lf 1056879) (lf 9002983966861419020308) (lf 1056879) (lf 1056879)) (lf 954858784151683107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891933633462330) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 8265123215508996046876) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843413) (lf 1004400583371014164) (lf 1843413) (lf 1843413)) (node (lf 8657969249) (lf 118753161773092) (lf 8657969249) (lf 8657969249))) (node (node (lf 15944059559947) (lf 8855139796094808195088) (lf 15944059559947) (lf 15944059559947)) (node (lf 2039991) (lf 7822257251347178405932) (lf 2039991) (lf 2039991)) (node (lf 7047274535) (lf 118753631862852) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 127550328700976) (lf 3506485) (lf 3506485))) (node (node (lf 85771907383428) (lf 9150593946049359642640) (lf 85771907383428) (lf 85771907383428)) (node (lf 61028197556295) (lf 9298276001523035996206) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 765686710691774472) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309933)) (node (node (lf 2214797329) (lf 16107044888) (lf 2214797329) (lf 2214797329)) (node (lf 1761367) (lf 9150593980134220103758) (lf 1761367) (lf 1761367)) (node (lf 70926621122649) (lf 81367081975828) (lf 70926621122649) (lf 70926621122649)) (lf 878294296783290396))) (node (node (node (lf 872488965) (lf 16643981379) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 9150359772062875484200) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827035) (lf 6375899172) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 1044943972181000228) (lf 3326221) (lf 3326221))) (node (node (lf 9731956871) (lf 7822194185559232315408) (lf 9731956871) (lf 9731956871)) (node (lf 138001260109979) (lf 8265096202707324796972) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500754985) (lf 122610042732618) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 972875381953036338) (lf 3260741) (lf 3260741))) (node (node (lf 48929945346057) (lf 1134992876326060056) (lf 48929945346057) (lf 48929945346057)) (node (lf 1843345) (lf 117660227125306) (lf 1843345) (lf 1843345)) (node (lf 16577896691) (lf 9002902895471056437256) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 88859811120682653817520134) (lf 1135024762163740696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116066455) (lf 9150666047623862812768) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 81368424251412) (lf 8389615731) (lf 8389615731)) (lf 927848736896958504))) (node (node (node (lf 4765048839) (lf 1008923977362178134) (lf 4765048839) (lf 4765048839)) (node (lf 11216124826914795126800) (lf 119858042454056) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1925349) (lf 1004418176765280294) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 8560054953404329705510) (lf 3391773) (lf 3391773))) (node (node (lf 10035244966473436872712) (lf 7822239221555506102288) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 565315) (lf 8043600166933097791534) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 666607512983797768) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162451) (lf 115455969345604) (lf 3162451) (lf 3162451))) (node (node (lf 14698111115) (lf 963864884028997656) (lf 14698111115) (lf 14698111115)) (node (lf 133605361361107) (lf 116562057658446) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131093) (lf 4563697676) (lf 8121131093) (lf 8121131093)) (lf 107212047581200)) (node (node (lf 57727112241161) (lf 8855193845887406506012) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526963769369) (lf 1004400582565707784) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727732084845) (lf 972858889278619668) (lf 68727732084845) (lf 68727732084845)) (lf 963877534184423468))) (node (node (node (lf 9740061028098951421958) (lf 963849490866044944) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 169328146415636) (lf 9298275998224501112872) (lf 169328146415636) (lf 169328146415636)) (node (lf 7315726437) (lf 7248273456) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 9003056034351061729318) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 119856431841296) (lf 14161207443) (lf 14161207443)) (node (lf 12027736546106338197510) (lf 131953073193006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 9002677715489687502856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408225)) (node (node (lf 221207) (lf 837769590141796376) (lf 221207) (lf 221207)) (node (lf 48933972254741) (lf 123159932829786) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 7248150540) (lf 2023543) (lf 2023543)) (lf 107214866432024)) (node (node (lf 96218878664843) (lf 9150368772665060474908) (lf 96218878664843) (lf 96218878664843)) (node (lf 67626072629275) (lf 6375899148) (lf 67626072629275) (lf 67626072629275)) (node (lf 1007711) (lf 801731996492808228) (lf 1007711) (lf 1007711)) (lf 981891932828155950)))) (node (node (node (node (lf 1335429) (lf 13826023502) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 9150666010240467468316) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843357) (lf 122605479215124) (lf 1843357) (lf 1843357)) (node (lf 3227907) (lf 97861098684452) (lf 3227907) (lf 3227907))) (node (node (lf 9887652990688889487364) (lf 6420223621556246741008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1531963) (lf 9297996777246626889772) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 14966161476) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 108858899480624) (lf 3506487) (lf 3506487))) (node (node (lf 954848892909928580) (lf 9298275985030361579536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12322920488879339913230) (lf 119858981978166) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722695729) (lf 972852292208689160) (lf 62129722695729) (lf 62129722695729)) (lf 3457393)) (node (node (lf 319523) (lf 963883575726948376) (lf 319523) (lf 319523)) (node (lf 48934106488855) (lf 9298122900026426048596) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872528070710259515480) (lf 972858889278357524) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 13087506460))) (node (node (node (lf 1409392645) (lf 16913031292) (lf 1409392645) (lf 1409392645)) (node (lf 130853629116558) (lf 8264925063722461151272) (lf 130853629116558) (lf 130853629116558)) (node (lf 1585337444088922200) (lf 14965882916) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3457297) (lf 127550328750116) (lf 3457297) (lf 3457297))) (node (node (lf 11745222791) (lf 8855211853688846254096) (lf 11745222791) (lf 11745222791)) (node (lf 2072763) (lf 8265105209906579554348) (lf 2072763) (lf 2072763)) (node (lf 13282196226605860044900) (lf 134155384815690) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260743) (lf 9002902918560800620594) (lf 3260743) (lf 3260743))) (node (node (lf 10330573015638421454868) (lf 954855485616750616) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1728595) (lf 136351925076026) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 9002983960264349253640) (lf 16577880275) (lf 16577880275)) (lf 3416479)) (node (node (lf 127005875364007) (lf 1080987063388209176) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798002144061472918) (lf 122604673818632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 1044916484390125588) (lf 8255135803) (lf 8255135803)) (lf 1080971124227833896))) (node (node (node (lf 13355786375) (lf 1080987068958376032) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 138549740404776) (lf 3959873587) (lf 3959873587)) (node (lf 1925351) (lf 1099000915765919782) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 945847186716229670) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 9150404794865009737744) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 9297978763947629002798) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 74771354189832) (lf 1925227) (lf 1925227)) (node (lf 3424597) (lf 127550597431364) (lf 3424597) (lf 3424597))) (node (node (lf 10477894764999764770828) (lf 1116987273641295896) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8043744303020015894674) (lf 136353267253326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 127550328438796) (lf 136905641320661) (lf 136905641320661)) (lf 878296495001272336)) (node (node (lf 57727649128457) (lf 7822194192156302082076) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709622509781) (lf 1004418174752014344) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711438235534573676) (lf 7969885233938512265236) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 1080971124496269356))) (node (node (node (lf 756683911430455428) (lf 1116971880478343184) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11437260579116744491030) (lf 7822203208151649861676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7852630117) (lf 1004411580500721714) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 891806191956049962) (lf 3326247) (lf 3326247))) (node (node (lf 7748434236364146507923) (lf 138548129792016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035945575865442498) (lf 8265069182209072152622) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314358828) (lf 74771354386440) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3514795)) (node (node (lf 516119) (lf 1116992771199516696) (lf 516119) (lf 516119)) (node (lf 12544308436063486509076) (lf 131956428636256) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 118753161936908) (lf 7986667575) (lf 7986667575)) (lf 116561319460888)) (node (node (lf 129204227498123) (lf 102265050841116) (lf 129204227498123) (lf 129204227498123)) (node (lf 16846119123) (lf 122609640030220) (lf 16846119123) (lf 16846119123)) (node (lf 115457138689183988937637950) (lf 1044926379994693668) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 927848737836482614)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 6862963506918730334248) (lf 1433647) (lf 1433647)) (node (lf 2072733) (lf 122605479493652) (lf 2072733) (lf 2072733)) (node (lf 3350935) (lf 97863783039012) (lf 3350935) (lf 3350935))) (node (node (lf 1171471) (lf 8264898028930557345808) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957843482) (lf 119858310889516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911047) (lf 122608834658374) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 115455969345584) (lf 3440955) (lf 3440955))) (node (node (lf 5838675991) (lf 819740897712504856) (lf 5838675991) (lf 5838675991)) (node (lf 1071978770998018190) (lf 138550679928886) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209264) (lf 801715505026449416) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3277173)) (node (node (lf 1400995) (lf 981901273039798296) (lf 1400995) (lf 1400995)) (node (lf 103367511432038939215052822) (lf 9150666041026793046100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130805) (lf 747678905225494548) (lf 16712130805) (lf 16712130805)) (lf 1080971123422527516))) (node (node (node (lf 4630683653) (lf 1080977173353726030) (lf 4630683653) (lf 4630683653)) (node (lf 26941189333009) (lf 100066832859176) (lf 26941189333009) (lf 26941189333009)) (node (lf 12987084341976450662432) (lf 14966161444) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3375385) (lf 115455969345572) (lf 3375385) (lf 3375385))) (node (node (lf 26939175854093) (lf 95667175669776) (lf 26939175854093) (lf 26939175854093)) (node (lf 1417373) (lf 9150593961442522431532) (lf 1417373) (lf 1417373)) (node (lf 136905372803303) (lf 1099000918718709842) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260747) (lf 9002983983354093436978) (lf 3260747) (lf 3260747))) (node (node (lf 1269787) (lf 1116985074618007576) (lf 1269787) (lf 1269787)) (node (lf 102158438020456222141603906) (lf 9298113878533520130106) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 81367081844748) (lf 16309182643) (lf 16309182643)) (lf 3539325)) (node (node (lf 8486322021408760414342) (lf 1135039055815114776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 66526426882133) (lf 122610042732607) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980598971) (lf 7305712375291212873748) (lf 16980598971) (lf 16980598971)) (lf 819749701120606252))) (node (node (node (lf 13355901063) (lf 756683904919994384) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376620322978) (lf 9150539916047970631720) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990891) (lf 6375899184) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 1098969576328527910) (lf 3473695) (lf 3473695))) (node (node (lf 3422773267) (lf 8043618164838932889616) (lf 3422773267) (lf 3422773267)) (node (lf 1459221259480481796) (lf 8264979110216524578862) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960491) (lf 666607514057605128) (lf 7449960491) (lf 7449960491)) (node (lf 3424599) (lf 9002983994349209714758) (lf 3424599) (lf 3424599))) (node (node (lf 1279039888305586188) (lf 11677319192) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1744981) (lf 123159530176596) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 1044926379994693644) (lf 136905641205973) (lf 136905641205973)) (lf 981891930814890000)) (node (node (lf 128104447402121) (lf 9297933718055750565916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1117015867454570708) (lf 1098953083654234120) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2072827) (lf 945837292856688660) (lf 2072827) (lf 2072827)) (lf 1135014320024813612))) (node (node (node (lf 92368641532036) (lf 6420169578360718196752) (lf 92368641532036) (lf 92368641532036)) (node (lf 12282388647) (lf 9297942734051098345516) (lf 12282388647) (lf 12282388647)) (node (lf 7852564517) (lf 122607492759602) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 1098971775352274986) (lf 3359023) (lf 3359023))) (node (node (lf 46731190542357) (lf 9150539902853831098384) (lf 46731190542357) (lf 46731190542357)) (node (lf 8486466157489704943750) (lf 9150539919346505515054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 74774038741000) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 1269903) (lf 1008908577555300376) (lf 1269903) (lf 1269903)) (node (lf 16443416787) (lf 138554572243056) (lf 16443416787) (lf 16443416787)) (node (lf 16712130775) (lf 972892974139195404) (lf 16712130775) (lf 16712130775)) (lf 123158389325848)) (node (node (lf 8633913991695816810658) (lf 119857237147676) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1126021967331868826) (lf 7248535564) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023647) (lf 972870983906312228) (lf 2023647) (lf 2023647)) (lf 1008913531129298998))))))
set_option maxRecDepth 524288 in
private def p26347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52639181488d0b1c8c342462b8e4618aa370c7310dc11a0e39886828cc71cbc33146118e5e1842367c72f0d9d17de3a585f68e031d142fb46ff8e9217da37ec7470bed1bee3a085f68af31c942bc444b8dfa112a331c6fb08951986380844a8cbf1bfc225417b8cc205ea32ec65f02f51966331817a8c9719740bd461d8cb205ea0a4c64b0291003e30e800e8c2f185c00746118c22003a327c18d084a10f437787370c9e050c0ad87350b6a175437687430d3609ac14e4299858e0a6214ec2c705390a7e163829e87e7109c1f9439d88520e721cfc429073d0c5e2158316860f0b4c183430b85a60c2a182c2d306090d1616a8344886f109421b4439884a10e27c3c19d1f0d3e3e16c8f8e9eb3064c7ac4f4f8a7e3d3a78cc2cf1e313c9e02b8f269e7f0b1c79f4f3585a23cd218fc433063d07f60cf81fc8403067c10041ff833e07fa739c1a11ce50d5616c8354837f06740df41bb833a06ea0e0c19d0381080e0cf82029dfb022c77e425d83420972130c1a104c10d7616c835c86af0b641ab41b9833a06e217ec2d705f90ee621883b8876f10c41db43b588620ed2132c1a104c9097e0d0825e84c706841314205833e081217fc2d705fd0bee16b82fa85ef0b5c17b42f985ae0be21adc2d906b50ec621883b0876710c41d943ff885e0ffa7c8c2d71f5d3e1616c8f8488d311a47c84f1788623c5a79cc1a11e7113ce0ce84f29f83120c2b24fbf826e3ef637886438e56190a064c18b012603240b881569f7706e40df84a10469196e32d817a9f7300fc1704fb7890613347dac4590ac919e639586788d2b1cac34a4fb38a0e148a390c6b10e413ec6301822f030d3ebe03084a705fd3b3605b80b500550b8616782e09bbb116c01081bc9b9b37741b1837106da37326eecddd06d60d9c6e74ddd9bba0dcc766435985b20d627d6c14302b53eae05681868dbb18342148fa306721b9437387430e6e1bb436e8f5b02ce0e727d4c60d079210ec7d3c18d1f4b1be40ad86578d4e195a7d1c1470b6e0ce41f9443f884a10fa7d0c49d09a13e7e1e683c9077e26a27cec5030a0211aa7cdc6f10e531cac394443b884a063421d4ed19baa3b541b28ed086b314fc1ac4f9985b20e327cbcc23197e0da464d4f959d2636ec1b48ea086b303d41ac47618f721e1c03387609f27264403388f49f23116c01081be8cfb1a9433e4ba39dea2e8c19c8ba89f1f03ac1ad4f8d8032008403b4f8b9f063e1a7c4c431085a0f8a7c3c055037d3e16217843106a93e0e25284a10c053e061b283691a513dfe16c83588e0f12f403686258e0e1bac3124ef18bfe3bc27bec04300f53dee16b849b05f53de60ce849d0375089605182249eef18142a685d49eeb11cc25e4f7384663dc6285850908d53dbe1c883d285bb0b3c16e41ed8332020c0f6467b842619ea7b6cabf121e024c5094f6b878e0f145bc4f6988e60b827b3c6070ba93d9601d82e388f20b8a33dc47909ba0b3c0cc8083007607b433d82e28d631bac3584f638bc20e142b3463d8d4a18f27b0c45708b2172a7afc44f08a2172a781c4a71e053d76083815a9eb70f2421d4f59884a183c21e4f5785ae10cc21882fe9eab168430141eb811207aa76ccf5508fe11ec76c4f559c5211dc7154f5383a2072c6f84f519c0e071c7294f4f81ea0d7213dc2c904f5188e31186aa9e9b00d416f4f4b85ae016c05c82fe8cff1d0c33f4f499b1e071c6cf4f47884a10f40ac8f458dde16ee39b864e8b7316ec2dc846a837b06740de4f03833a3c0a7a1c4830b4a13327a0c4fd0482147a37ac6f70de93cfe2db814705393cf62e385010c053cee21785c90c053ce629f80f504c13cde05880d49e6b125402782f09e673bbc798c06b1e5f199c311c7310c453cb638686689e571b6c3a1863e9e5307547774f2788a6113417d4f258a2e13c2791c4db09e13c8615381869e3f0b7c27a8f1d8d5a1c36391870c8cf73c7433d46bd8d7a3c7639786a89e37006c0098078834b00ec0cc820f0902069278cc47d007e0dcc1714f178b1204a41da4f15831a05ec21d86590e861bb2789c17b0dce1cdc32d4f118d7a1cbc3144f0f823e15c409d859b1e1b191c37b872c99b70e2408944f78a0e08da08cc2c9023a15cc13e859b0d221d0c393411382320054089407f80fe085c10a8cda80ff334410c8cfe80fb01fc008807c89e712740ee828500ba06fa221c4f7088613ca779c0e5021d039e26d84f481cb039c07281868e0b10cc286831e8cef0684779461f8c3e19da35cc6eb0d711ad639786bc8c27184c35a46d18e5e19ea30cc6190da1185630a8704888f12f422385528d8313d435e872f0e1519c639886708c37186c360466f8e5e19ba785c48f09793c26075837d022d3c1e37986378e3218da782c125024e00aa781c061037d3c0634d87430e6539ce07482608adb01cc03a802a8193024c06445678ada11442b34d639aca358c10d8e729acb085c10a82091ac93bfe6a58e13042637f277ec19d045207f277dce451c1e08646aa4ef99c9a385410c8d5a9def086c10b8d709deb0f2c1e483bd13593bce074853504c13bc60b081869ddf06540d24eed833a116412d81c0974b016402e818697472e941e483bf17452e965d683bd17493bae167836f05b9333e7758ccf005e00cc69e4ccf9dd6337c01c8cce9dd700c401b803d19a1) (q (ReplayFast.packedGroup 6 0x18740608134835f01240d7461b8a1a186a812c4e504050a7e0b7829ea03f056c0b78134a02f03f40c4815a9fd716cc2eb451d848614727eec6470d2d3db634e86409ecf40a40ad478384d23472044c78301112e1e021807896870c544bbc6c90de51e0e20e8783122623fc15a88e512ee21da592c2571e7d299e12b829c92ef16d42a8860702060afc45c84ed0ba61ce4346827104e6095c0d188d7051a228a3a2c1910e891e0e15a84170f0524fe12b8b368f0710742e685670f06181c15f8977049224fc5338ba3173a2d1c59285510206095c7458b3b1b75299e3038977049217342b3828d17462e7453385510346385259dc0e904b926b609483b68f072ebc304878292ef2afc5598a950aa216d42ea8f5b1eb124fe5d189b88f0b092c1248a2e8f072ebc5a589bd173e064c2da85510e8b0f2c34cc43f0cc33d6c2ea465384f617de34c85f6836b18247ee41b1846e06c40da82948c3702e411b457982ea033a2b7c57704f50fce376843c8113281447a901f01122df2090c04300f2024600e810e8113173481285670ca60c84303818b011205c40528b870aa23d7432a873d1ece17642da84ed16760acc5554089811217342b3811316c615440838dba81130c8422084030492186c5ab824b0316048433080fd166e15e427d842b0c0e062c16381430122056c32686e50c3a1bec04483f3023615bc19b83b48cc3092c4c1893f01220a344bb465383163db4813461b85662a9228ac249154902462da81430c0e062c12b829d0d421a6c32a873302b6175c07e85150f0a1e0c4cd842b012115e60a18b730af22c741468a548af3109c16382571e7e1a840bd811d024626b2044c42b058e1a6c362861d0df60a7c14e8315062e022427082590736124c185861b0af115d67f58134824316d42d98b4281f7033c329815a812316d40a182c70c0e062c12b829d0d421a6c34e865502f61ccc38080fb02ba048480b85d70e8a15d40478091001e13a4330502b8e7e05727b6d02b173a15441598f6d1ae140ae12482b3157d40a632a86a0a04f2e745a38551020e050c2da815b0e7e3d9a812c40f16f1408e321864a9ed3196c0ad4ba389da09243048f591ed21bcc2f68ba2a0431cfc2ea501da03a28127a9c0671ea5407e5028609031a3fdc32786ef0e3e407c48988e5056622e427685d70bb216cc2a88909080a23fa80fc18d1fee1bbc2dd86090c9e407c5a582b31586024c0af80fd1379407e80e82b31fa62a9280ec6090c9e2cda80dc3491e2d4066253806105f93eee05c8fbaa02f15242d78f669fc718bc35940fb81f63f8a80ac4bd20271854355501180860144015500f9eb610fa7e3c4a305f905667e38158a00b06341e580ff200a10ea373c6e70ddd403605280cca0173fa41704ff582863fd2144c28904c1402631b865ca00f10fc802cfbd0279400e27a90018c5e1c427a0cf411eb13ffe2c186028a7314e43014ffd897a3fee30a86669ff313941024ff78c1210f27a0c6f30e2e18dc376867f0496028c27e8f41044a073c0674ff58b6a0a7a7f9c1e7053d3fc621f8fbd02753da63078f691eb13fbe0d381e29fdb08c411b850904053fae32186349fd319b43594fe78cfe18c27f2c0ab062d17262e483fe9fc705040ad4fd3831a09240498f591fa61bcc0b886370199196e2dd865a8e7f195c39f4fe1840a08727efc05503793f767b4843c9fb7047c09d4fd99e5a13d27e9c18d1fa53f5e07f815a9fab02c411a4fd39eb23f467a2815c9f9f02947a94fcd8c6e033a7e5c14302b93f267a2843c9f8f16ec3204fc58dea1c6a7e1c50704693eee28682349f5f12747c3463b819e18ec28f4fa381a2194e31b86529f1718643574f698bae3d6e38f86ee9ea73c1c0674f51839e38427a6c6b10cbd19f633e86609e8f1bec3764f1f870e044a78ac06701260342028c05100a6061a38ec17b0dfd18ee31d871c9e1f02940674eeb9c0e11f470a4ed18c1210fa5d1c7170a391be628382328d471a8c37c474b8d360a723a4c0f50a7e098a3a3cd1b08f2344a3a2c5d508ee175a3a1c4251e291d061678f1e888f11c42234737833a3eea36ec5710db91cd67cf8ba28e6306747c5472f831a3d1a395c3c71e1d1c966e68ed08e473d4c7a847198c1a3d6a37bc4271f451bae01a8f68844b0b2c11242e3859e0b8a374c2cf1e9907ae27081ea84470b2c111443d884a10f2175c2d105d50bc616882f084fb0b2413e41af832e06ba0d6c197035906ae0cb81aa86130b4c1844279859209e213bc2c904ed0a6e163829a844f0b2c11342df859e0b7a353c03f1dd50b6e16782da86870b541a142ed85a20bb2177c2d105dd0bce16882f2867f0b5419f434785aa0d1a1a0c2d506810fc621383f087eb109c1fa431588560c5232cc6a70cb11a8e35386a28d331a9c34c46498d4e192231dc6a70c7505ee37b817a8cab1bdc32a46cb8dee1b2a352c6f70dd118e637b86388c8f1bdc323400f8d4a003a343c6a50d0d19b6352866c8c5f1a9431746278d4a189a316c6eb0c591b4e37586d28e2f1c6438b46c98e321b2236bc72b0dad1a36395868c8dbf1cac36f471f8e6e1cd2373c7370dcd1b5639b86d48d3b1cdc34e468b8e6e1a2a37dc7430df518763a1861c8dcb1d0c37246db8e861b6a362c7430d891a6e3a1869a8d231d0c34847138e261c7a371c7130dc5) (ReplayFast.packedGroup 6 0x10bc3c48b99070e15342d58bac8f13047c0c883c50c121cd67df843e8e43015c7ab410586e60d9c0828c1c8dcb169c7c445e7886210cc878439598da30f21c9c5e108410c4e29a8262815302a46608313070e30741c2910d19950c4e0548cc101cf10b421883e08153039c1898fc50152440407383950b660c4c2a1842d178218040c28431084610cc1c8839319463e4419c89a1132a18242ea87330df613fc11b8962872b10b421789b1077a267a189c0e7077617fc88785ab183a1cd4082d0f91975039e20e83bb015244045e084230bfe041466589b30b5616cc07385e70c120f0c4968787028a06343648cbb071a0e541c980f902b61934372861d0df60c4c1fa46c9886210bc7a7838118fa19761358c1c8bcf041466585ff077616ac05485cd085a4422082cc9322020e2c1bf8c1d19760e4465186a70d5232c421984311f22314c0cb80dd192600fc1678bfd010a184402382f881cf10b4219899a8153041420f80a9134a3074664842d086632c45fe8c9309b600dc042847922060b844d08923132a1acc356862f0e1a039c2778fd309f64412082c0a9134a30744d39103192502a64d28c1d199244045e0842d084610bc219835f083610744da87890f1626744dd892f028a0634082837f070a324c65d8cc1007e0b8c06e8391072a1aa4053861d0cba1bb436483170bce10f2053c0a701521842082c42d083626ec20e892f031a10bc4da835f134a307466491010bfe332c23b90370b1a16ac1bc8c9319760414171833d0e4140de21689bb220210c44e090370ae2183421f86f10e52166a4d2c42d086217fc4d2841b070e0e2c4dd8cc10b5640da4d2d101085e43e465d9111136a0ce44d34735a20210b4218842f07c6330439a89a4a227106c888c41f0225443e6659101085a17fc66085ab06e226964d283c31341266e4cc83c3133526ce216842f136244042ff8cc10b5626ca886c26d1879442e218842f21ed31b610a8c6c93670f0c4d95109937615344dc510781aa0cd2882c60f012a435c0c68219164a10f2370c6e10d55440e1b9836919963f167c28cba964b3f1428f45b78b6e413c59251018862262287fc02f018a08548458070a06316342168431079e40c287ec05500f543ee1af836117ee43e6218842f06ad3e162998f8486af03ac1ab50f785b23d3a87ac42d086216341f350f397e63e445f550f180ae0be2877c6090bb143b626d90b988f242e2875cf9b087d43a6212854b0e323e6c2cb50e788e60cd428882db211f404c25d490583ae423a481c9031209439602781aca1c7127486741ab84ea06aa329c5730ca533d634e829c99cb3394134826b19bd3396672826d19e94386150827f04b9437e1008457037943767fd8eeea1b7075c70a44438b9a110a86cc0c521af021404b40818102184286ac3e90afe0f82869c08521a3136c18450cf84fe06fa866c48f035d432e24684bca19309fc13050c78b1240fa360c08509b61b041844cd7807200cc66b46738d0a19ca862cf8b05c1430e0e28eeea183010482650bf8b4e3d8a85ed0890dfd42ee098806ca167169c2b3470fa1661c3c27a50b985c242de78e84f0a16b0b847c58342a1671ac478c50b180460972857c21b1ddd3cb679684f0a15b145c10c84f0a157123425d50a9818a21a2853c03505c2188c0355073a0e63bba852c6b90cbd420e0ff908303f9428e34a864a8223059408850a1823e40e484fcf0d026d4276025806ca137117c2b250998022007408a50978cce1854836509584be097422c9093803a0702848c083012d423e28b84baa11b186435b4903878e0f3c4814905920a21dc1e2890ea1173cbc7775089885602ac0bd50878b222642842c4a700c20702841c45700360702840c05705f941fe042809aa0fb11041f0507b8d2e191c09b507981ea14fc13250778a6a097a315c62b0cd141d62418568a0e719ac35882dea0e3010c833506f891a012c178506d891a3dd2835c49b05f941a629680e30685419e0758114a0cb01540dc451d89fa1472831c2c70b6a1bea7f4c04105b63fa4777435388b20bec1a95061833e0674119435386a60ee282fc4c90a4514e629e853884f315cc12b82788baf16d42eb505d8bfa148a82dc5b30c1206343308ff69687064c0528b43087d4166024803500da188c16e46998c121a6282bc1430b6a0a722c3c587051540360c9900ca0ab15dc091827ca0a70ad47f650518d2a1a7a827c69d0e0134e67548d3903a23922826c48105c1412e7ad85d8a0930eec1e783c3076226227e8c18d028a3f4421f5047823a15cc13e5045a08a086c10c8e10a08b35b410b8d569b0f392475482151b0d410e4c690319ed62d9a77dd0311321360e77d8d830436085c6b54d839d4a08546c1504189da176281fc12907713fc60c88ff0836b16cc0da503da0762dac1e78988a0770f0c1e28990a07315c42cb40f3823a3bb2077c0f301de061a81bc9c1078626ba81ac11f1dd940ce1e58b62a0630f244c3502f8026006c03d4eed8c1a06441e78ff085133bb414447218e42154a2b7c1230add405680a82de89ab05147ae44d389a6113426a4f418c1e3d02816cff71e0e0332804d009019904b60c98425019e18c431b861d0de604b421f502986920ed27d1cfa302ad03060a182c7031603040ab80bf018a409e325864302690306328864d0c86))) (q (q (ReplayFast.packedGroup 6 0x10c42558c610a46145c5d389ab07962e525a8c5350ac9207e15081fc8dcb30e40e98c688b2712ac40f859318a22d445f586e518ad2fae1368c2496a331545a88c4f0cba248c6248c6d08e60b84354859318a20e1462b8525189a0b4438584db0cc606546124b518b263144218842f05b23d3c6238b5106f6318a5a8c431085e0b647a78c471f0a318a2c9cc490956164c40fc00517d5164e636847312462ee4168870b085a10c421184330cba0b8435486b30d5e184c367863d0dc631f46338c4f07220d0440f8b5116ce0bc4053804d0b2603f4638459382123dbc2c98145031a18741f94c67886210bc16c8f4f01ce319a63ec431085e037406d8c4f21ee311a638c923086212ac6388b5b083a27f2638c3bb085a17fc1c88f6b189e039c2d54c6d80823092633cc4718c709ac62b4c1d80aa076c13f90cf08b2097c13f8185183930f60c2826d04ce318c62b8c8300aa076c13f90cf08b230f2631c267189231d40ed85350c02061402a827f0372097c622c2a1046919761af865d1f0a311464683650dca3242622c35f1f0a0dbc1b490bf1971197632e8c4504da326a622c65d01f210c421783731f2e0b647a782671905197632e8c3106e6310a32ec65d06be3e1461c465d86be0da41b2865c97b71ae4335492392462e3e2188433171d248e622892317421c2c5ed803308ea241410b87090cda305a5edc43108662f6a622c4310866318c7c88c4498a7169c36449b5808211d4255800501f60dbc8054923895626d4491839309e9248e2f38c4b186601544918459030a099c5e0827f03b630f612f8c1d85421cda4dac5e718661e241368c4b1246116425584f504d22f0413f8e729247248c61e8bc092471c846198267189612ac4da470b8956121c247848d12462e843908c4b0e1626d63c584f48e17123c24689231742121c625870b04ce30745e04923891e12344918bc109561c2c13389b497330074130492392460eec246848f0bfe12ac629813117321e242d59086973314d4247848d090e2e643008185189609fc130825f003a0a8411a81c098a712ac247848d1369248e246848f0956248c4dac0051369248e246848f1246314c3c44bc1886210cc5e04923891a123c4918385091a123c372892298a709b43854c3d8bce312c60ec1db00aa433a5e0cc771f22311a5d0c43108662f4c7c88bc8973310c421982f6936b10c421990f2934b076c7c3499b8cde188242cc1c903aa2f22385c43108662e621c1c38321f113d60028be4897309fc12f444980820b7a1f6c1650225039e1bf8f848137153c5d04005815226d400284750072026c07d866b0d62039c16f8c9681cf02a40ca84750072085407d84490cce18540e9851707da269460e8cb70972164407344498cd61ac41af82e119120fb464b409b936a001401c8c6718e2136c10d8165072631cc04d811287db136c0428bad09ea0d7c1c58c3c872b059419ec0e9021d03ee01c8475042a074c77740079ffa3bba002c9b501f602a4300852300762eb461f8c8d08de00ec0038003000a10c46448c611336136c28b82191e4a1c2c35a86630616149419e833b19360e2c5ca40fb81f630fa16ad01305c103ee4da80fb0726310a07dc0fb136a05945e040fb815226d41af838701f6026c10c8c2a81f711bc222844909b6319c6448caf0a2e3d942c883950d55026e4da835f015211bc5d6809b1956319c64482d50a2e42dc7b2409b8bfe150c4da83870b560d7c300852301522eb40c2842d08660b4c07d809b00c6441a07dc46f191a266c6488c610a4a164479285170e162164331409b810a11bc16f90ed0d521acc28b86b50c5e31a4869830b21ae026c1f680a5031603ea61ec2d30cca19ac35882e1191a326c4cd85250cc5307e2f38c3289eb10b4217866b0cd218b4386809b09ea05542e68420983b0e2c5d68cab0cd61ac464482d51eca0d84073c0e7195d305e23a8f2897fb11d47774bdb994a3e4462a439382ca10b4217838b07252f0608989b4975b0e0487c4b99891e12345c7cc251f2230ca4dacc17182200ec054847305be1ab43868c1f09b642b460649b38a220cd24d2c4310866123c2468c4d1f22327a4cfc63f027526760098202933710c4219848f091a31247c88c84932b075c635492f80961234239842d0866439c05d90a6924710c42198c511f2232823c5c04303b643f23c4c4310866315c7c88ca68d9310b421883e68cef10c45ad465d81ce32421cac615096d066e0748262820b09fc33b40a983360414054838b183a03f40cd8c9317fa00ec1af8cb105ba1acc317808501360e545fe419b992604147c28cbb03360d843728cc0868b14b41a1419b815210b421883e116b62d7c1e28cc0820b324c665819b06be04120cdc19b008230f20cdcccb221a066c60e8ccb0a9a0594054842d0862044c78f8cc1078e0f3c20d8baa83373074665865d0a4a0d1423e82e10d521b3c16780a9178210b421185ff086633240b28f1f198216ac36480d701d20d0c63e811f078a066c5c78a13014e06240a28f688d9311f40878043187a2ff45ed8269043631f47f481c3038e0a5413f8c52868b0d1432eccbb19960b643648431085e0b647a78c7d21f219721a2cccb08fa0b8435787130d521b3c0548525067e0d1406e8c1d0f12154c2c683c719820e1c7c44789983a332c054842d0bfe) (ReplayFast.packedGroup 6 0x143405890312206004c0218fed20a60adc4ea8aa701fa366c69e8d931b3a36446c584e91b8a12542a48f4c8a3343ec1468293013a14640445101a0c61c9a717c05f189b3fb479082308a332524824850d066a110420b840f13aa2a6c08980fd079a365a08ccc5305ee006c05b8c4d1fda0a9c11840f3a202070c14682930232076c88285171bee3da4717851900c625245418aa501e62a84886832f1159443624a804f0486063c0d6872b220f19d435c8f34a20b440408c8f6903b6018c149828d038639247188df9091a013c227844d12922a0c55280f31542441405d83290a1e087c0d68673049944165528949009e11b44568243035a19d435c86b11e6a0e3c1e38e4507ca0d7c16d8e2882330a4c146844d0bfa078c0d38319220a145c28c8cfd12922a0c552811907760f3409883c71536366454e83810761441667f809d115a03146ac5101a20243ea881c07b21f3180400d805121f2401a880d1010a2e11b48748d571c4e02ec01d82df0d6618bc86b8e36a20339242fd8601144212d40e68aa51bf20a3c39850ff850a06fa87dc09d21d13f6e1e38fda86330c6403082faa1f30a9c7f650f38a1a4122874ca21049622b2873c32f07d14336354861305e1136633884d9089542de153808d1fd942d6300826104be0a8c0768186a093412445650af81fa1cd23c2c785117142b609b816f02ad4116558841b15890226822850d0111027604e90a183060352312c62500d542262478f12a10f012c8095049848629d2822c8b9048629f2044c8b912ae2a245558089023a10ac16182b713ba40fc54a408981122b1a820cab50a9a2aca81fc0fd018140de08189d6a067092c43e409d889e11347e280d50ef602c428740998b4e0fa2001c09d00060262809c035202540c602b8f7aa02b103c19a501380d6402631186e8a00f02c41184ffd8456143a7f4c5510a9e2b1a7e2c17f01a93ee602b82fa9f3f14346294f91a11e0b7a7c4c3250a1d3e1618c8c529ed70c9410f850e9ed30c647934f4f889e11347a74f65864a3cdc2874b9984fe2e648674f578e4e165a7a7c22b037a3cfe00d82009e5308ac0ff4f2594ea3c561208aa29e2711cc80a4ef5878e4282760c191200d06c605b81b09d6f062c78a474188f21d026ecc1d121fd371601d82de98db1814636490588de24126dfc4811fd10a2602e82889b0f41146c34cd78c0e41023a2c6090e891b761e186dc99270db46494bb781e22eda4cacf9f1329332e01c90ae999311cc7dc4cc180760b8265dc2cb211132de1e790328e33109438c4449890211221bdc58906f518461af8610982f00cc60b4cb1839e4332657c04119ad32ae0c68ff699470b3c7b246eb859e1baa0f5c19903d51e9611f823b0f49328623986e8993f0dbc1704c9388fa0b82644cfed03f931f60218114935b16244d64c71892e12643014c6d879243a2634c57304f525de21e8977062d319e2fe85fb0a823e721a9c01d024a0d4a631c1e100f9315620e840d06b5314e24f82fa989b17f42188127076e311e02d8186987b2dec5b283cb13253076057818697d7123c0d64bbf977e09a41338dd8977f36fc1368eb6977b2ef4760826d1b892ef613482671bd12ede0c08ba98a72098a3bdc4330166061a1bdd03f02520dec1db47798ef21dec23549b58b1a410a1c1c3c3070526ce0c78191121d265677a89b91dea0f045d4427184ae09c2497c0a509f60c5a3b8d0d309b60c344d984f08dcb050c306818d087e1bc437686ef0e521a6c2dd859d1e7e09ac0ad465d944a019c457461186ca0dc41b78c9b1f0a32322c9c145073112ee0c6815a87e3064c7fb4399831a05721c1c60d2071036e136826b185901a662984ab00d200145fd80db095601a427a8383000a2fac239892317da2fdc5f490fb0a5a038c1c88397808242d2082c39120d1036e255806909ea04142c9406981b6314c034834598f6099c61d40698b26307403440db872e2fac32e892308e600fc17086ab0c2a1abc37186a90d9e0b9421685ff01b60e648858345209226321a2d06d1ede1b9206dc0db01ce0d121cccc5d185a26d45f6434584ce30e41c88344872f164c034805517d61974629892308e600fc17086ab0c2a10c421783970a660d7400a8399206201ec0e1906c873311cc01f82e10d5618541cc84ba872f2fac32e8c5308e600fc17086ab0c2a0e5c1f884ba8a531ca42cb44bb8e1612ec61d81d318d50fc61cb8c53073331ac28b8cc2872f2fac32e892308e600fc17086ab0c2a0e5c1e383910dca41b21cbc65d072e10c420e80fd13f90e5e216843105d72d6c1e28b5e80d3039c034892317d61974239803f05c21aac30a86a90d9e184c2168431072e04c45eb839101ba0bac5b343978cba314c4918bd9125e314c4ca42eb83220b9438584230bfe412409883c5096e2f5c5db82eb068613ec30785290a560ba637d83f280d3314c4918beb0cba11cc01f82e10d66189c31e86a90b2610b4218842f086626244c58985131a1dc4073806901ae037406d8c79014f14d4864406985d20b442118109014e18440c6814506060e5c5df8bd919724274034839903ae023c804439788460e5c1c88bbd1e260fc25f5cc53124610c46488beb187a2f4409889890722039c6464c3d97d630f46184beb98a6324449184ab09ea0e0c64683910716325c6488601085a)) (q (ReplayFast.packedGroup 6 0x14648244d0f803a01e2686cd0f045634323e3c7c7153222b45418aa71e9f0b242b9811d010d3cfe020907298ab125487242f381b23d6c79f8c55042a085c6b28f4f1ac2071404e8f691afa013c24a80bb089e1134179821f0a1e07fc19482b7056a0a845328a6d139e35cc0c6826702bd0bce17981ac9e7f315410a82171aca3d3c04e80d30c023cfc89d9145020245340c38295050235ca79fcf4f08a2113c14790b51ae6453403d91031e7d45360218dfb84ce350a6d0cdfb21f531565518325144207140e9809d01a6113c226850f228a0054021832f1ed22524550860f00c611442fd86010bfa45341dd83cf07960f145528a9b153a0a3c20d83b10e6242d45538c550692275454f905b01fa09a46d0514d83223fc4760843f023a09b43788a830e520a3c2ce8aa4a293378c1338ebaa24703c4891509181de0d6a315c0390c564242001c039000618ae3158eee9fd705148158fea9a4b03f409a4ce599ca33bc1338d249ed73dac6764fc9831a3f242c9514786723b9a701c5a909a517662a686070ca21954394873d1eee17642f58e02a1f300f47774f5b81b23d6c0e290f9042e359410a8f4f1ac143e655190f91eb544ae1bf8f16a20f15346558f9b0b2943e612390e89ed7099c691413d8b3a1cb43238139827a059c09c4f5b9eb63dac6a88a2d042e08544e7893d01fa350c85bc38b022540ce0838fa8a03f062c655815f0de21bbc06286430b76407a7cfc16f02b53dae228844f056a354451682171aca0854101802304c635cc13381651a853d6e7ad8f45842e359410a8f45054236241348d729eb735445164f4588a2113c10b8d65042a080c6c4802304d2098c6b94e3f8e66174a66bccab1eb6335a0afccab1e8a057a701c5170b29354685b8a209a93352412390329a9321ec12489c298c7182432746d385f602dc1184673a26e01847cf4671892a013c88381ac88970fa41f3837907710dee585823b12250d1e451824914d503ce43f80fd10c5038e02e81be81b303cc06c80e303c20c047a78c631ed2034c2698d510b520a3c6c1913d229218048a290f902020054021818702560e3c79a86130d524532180cd491c05038e06c80f308a2113c226837b0386076c8a380bb00e6361c8a4828d05263da40698d51216a013c0718f6b17d60bce339825081c703cc8a4804f1b0e123c0cb844f089a180411e912b0a2e2fac70f86750ce21ae436980e30a1e08041868023011a0bcc0c3838f0255038e3008101030e038c6c182f1071e0e4409580ef1c7d038e168846d1c660e3c1d282f31c7e38e4071852d068e0c042254e33865e0f9a70cc04f17d5364e7198d9304d638628a3c0d906f6451c079514da29a08646a786a71a79453671486a71b35451e22782931e361464100912b224944e6586823b122914662868518a2671d241454e31a28e38a21bdc0d901e644e47188f6901a60dec89e8d83228a004c0219133052a2df44c789ad078e2da21bdce311ed20a54242832f07d20dec1f351478432353a899d12b1e9e414c8994e319b0e034c2fe8e310b56157c89e85fb0c020a3c39891450026010c829913314a62d8450181cd228d44ce1239133229724d407e89c89c63169c2424d519aa2086471851499bf208646a35147820e362a52ec93d14ba0f2c53248a19142092411e8247112d146619a8415081e14628a2c0b121fa440a89cc07d01b3113c22680d922723e228a1d141047a2df44c78e2f16ed45065768af112be44fe6268acaa27b44ec529823915dd44ee11e8247146544e679b80d8a26f01840de4cf199e2073467e50ff80ba43fa89accfb039637d2894cb7d079e2dda06cc0f301b244a447940d981e644a489a8293051a13e4892850d066a105406c5135848a44a45294dff9c8a08346ff51339b32145c6cd512f9c86145c722512d81fa365a894c247047a0924894912d03ba44bc898c50d117d44be19a8415225e13b447b512f88da38a467f8a391bf144b611e82492252078c45f822b2257361c28b8e039c06082c6ac5129848e42de1248898a0271a2c3494d49843208346a44b5599ca340251cc049202520ae2a78103079a379a30bc1910629026e2a6809a862b15cc6364149851a0362080c17f216e08c206cc8f316fa2c6c4c7882910562d545bf82c9023a15cc04383cd081e2d82043c54d0c0a0294215818f0b2e1cb439386470d9605ec83186fb026e04ec18a80d9010e16cc07e810100ca052430b414b82a2052c16248a19472228411c88c4947308ec1228a38a24f21d411d89688753017c1d482fca24b23cc11d8aeea2470a8c131511d879e2df277dccb71df538be58d8c4d83220f3c2b9811d0c1a447208cc119189a38ba890c8f3048a294a88fc879079a240288ec43f0de23d2e32186950e524472717c50d0c020bfc7a5801b1c5d4476634813704d6165a5cec9b5173904662868118989b143430083a918a6006c05b8c4ca237040c2a78de90a2e37aa88cc1030a9e09ca88bc6050a9a165a88ac3cf1579444672181cd1be9443e2798186a21b18340c883cf087d03ce0798aa2a20b254c1e1894e9bf70f3c1e38ab69bdf37ec6c5826b1bdd43ee4ab8abf078a2ae22a4c24b115d14662b3848481e711b42fd860101e6120c28c81e109a60a3c39885489e9b250c12089308a93318c0f087c30f8e28844a4824114ea) (ReplayFast.packedGroup 6 0x2a7236dc11d0bf617f41dd85a707b604e454e863f0aee1b6a8d2c103096a182c1e6813d8a9e04f28d1d037129a041c48d51a18b3a141c4a48aa315422a6c30783cb02061794760519f9e0a0eda8bbc28f0bf618042f291770e6244bc3abc1d30ead1b6e34886db233b0e742b7833704aa1502735c3cd0792254a3abc1c51cd517960318f368b3b141c3ab45998b3a17942cc519b8bc2159a3abcf2b15451d563ab875508d546661a583b08f0b1e14561518f8a9a18348c745298de2153c2944d6184ae35828cbc69118d13d5e2b98f56a32b46541228239118d465651d823b114529862a7854d14c1455e8ab8a2aa327153c82051918e663dda8c7ca7f086d27464e889c294ff1bc437787290e3e165c2f58f76915f22bc11f8a24946329fc5184bbf876e2efc1d8518d811608028c5cb810a9e2d928c4cfdd04f5461e07e89dd230b31344e951838206272a73ccc4d163d37fe73c8dfea3032c24587917f989a2b5a294c5730a5145c62ea873f02b5403e8b887328baf403c2eb504f8a9a413a8bec0fd139545ee34a827a9cf3082410b8e78a2f3080404580d4a2ef33ec0e98d349a17074c0e28d0a95530624395409d95520cc404e4d6583ae072c0e88df6860335941805175832231b42a585eb0e893d5e8318f56a2e7427c2cb515f854207fa554caa922be21a28b8c57320c5457e04e915f155245c414988f4a2e30cb414688f122df3134466516d884e16da8b5cad104ae2b7a8b4c0fd02bd2aa604e915f065a2aa411d8507052645061469140a00b0f3c657c60d087d0886348822095532524657915e8ca718145548a91150e09de21585b504ae047432942218d3609dc110829a88733efc21c4caf813a0cb45508293051a32ba397c18f0c1a1cbc0629004a2cf03f480f472f81fa0f3c306872f0e69459645f82391131457e04e850722be45941228239117d45968af809d22c222628b1c12905154586283823b14654576510915d1159457e51088ad013a141c8aec23f14e9456e0e88d98a2b328f411d88a4a2af22d411f8a7aa2ab218411f8942a2a728bc45c823f14f9274643e823f13a129fe45d823f14fd412e306854d20954546150825e921b24345324f4d9e9a091c11e8932a097412c6554cd78a9a335a872d0e5139d453e53682451229282e07e8103141535166ce82151a8940de07e9036a29b15cc16484f9056a0b0c5a28bb104ae16d430285f78bee31a271fc4f9056a0b0c47089110b6a418c2a68e3ea26315cc30581450b6e238415b89110bb2056a2dbc2c90b6d3e9e7d3843ca1d30dec5615049a0922af2872c9db048a223a486c90d048a2af285ac191031e227a1a3c785048e0d1a18cc1d703a20c6270eca85189a2aba5decbbd06330c6470e8e4a96ab33945aa504f8ba617ac2cb467394d6091448941198ce60462824c90d04762c127b4c88f047627b2795d0e91cff091c6a84e7d94aa091c5524e1d84d609b470e4e778a9a2b0273ad13b1442090453a47c7847a092446347c38f861f1a6c9d0491afb08f412488be9ae733f41348d228a2b145447a4d61a09e0a6a686cf2b02752efe092835a8e5f05bc3974b95823a31a20a4c11d01fa05221cfc571073d24fe307843e8d03047409b4319977a3662179c60f0c9d05665df8d92829306240ac813681b3049c0e0409d88a2180406c82f30292439410b8215013a3da403a831901620a3485a89711ae6095c133897b1a860ad477946758202061a312c3c51729027606c90e5042a085c0a480bb05e6070c226809d0632087c28682510d0219bc79b81db1f72358462a8d7c8c43010417043298c4a42aa18cd14f029102761798293013a439411e80d9042a082410b814901760bcc0e18451089a180414691310652143405890b5063201cc0ed8fb90202061c6b08d731afa315433a86b904ce3cd46a1838f01ca04aa18cc1c308da11340f181a704560c646868e7d1cea39dc019804b091a01ac31086270c261c2483784bd04d20e3c1e382671cfe39e46d5838907c90ca6872823d0292113c226850f06522bb204ec2f30526115406c90e5042a085c0a482f308a61144300914d051a454405890b5013a078c803810100ea061c08d915320760f3c58e8b6b1e0a07e449f8d72a2a7018c3078ff0813b076c04e515185e643941468435047a45028a7c44f089a3e228a6c14905e644c60f0809ca2070f2c1e78ab2a047408c09b44c78d2e047426350f381e2061a872c2f31bf60cbc0a450739e1a04ea7b4c09d02913d161f4834907cd3cc61c783e69c3308840f54dfb95420a4c1468949195f2a946268a828c8f00cc60b804b1e6114661e7860d02763c342cb414981b20bcc22781490a1a32bc10b8d65042a07fc10082b50542004c0118d73021e37ea263c6470275052606c82f30a32113c226850f1e8a085c6b282150456386419a8415098e13e40a44e199ac2113c226850f043e070c2368d8703c63ee46be8e190cde1c0c8554f4581b20bcc657caa30a3332bc2418f450a3132be28c8249047a08546b2821722621144227844d0c02143c115822d03c6040414690b500a235cc8a680788d0b0b0c2b345198a320784879846d038614646578eef0cd21a142638483089e11342878335043e1054126828d01123da40628f3f154e15346964f699e7e2a9c2a68d7a9eb70e1c1f645198526)))) (q (q (ReplayFast.packedGroup 6 0x2522044c25b0526022239fc7c90f8a11aa044c08906621f62397c6091b250226044915c8dbf125c26746d983a2342212dc94904b62a921cec11d04e2095c110868884b70e7420b825a8d97040c1f9464988b2117c287425b8c92096a32bc6cb1f391926207839c8bef05142d9815b07e31cfc7bb425b873a10541ce85f715320ccc8c98567206e17dc04e825b051a0fc443e89df13a6063c32443f18bf617f40c486570db22ad4545811d026e18fc32086910daa31a412a83f10a811b660c4860507e62a0a32bc5030a021cbc36f86498c0a0fce08e857322e5096e16291930ace40dc2fb80890bf617f414a89d1115e28c40c486051dea1f3c1f9825b0a820cdc1ba86d90cae19247cf43f38a061404044809d0eaa0fcc7ce45f7873a10542fb8ab1073a044c2b3844110551f3e16c82d7218e1f3a3ecc5f715451f0e378843e873b25241ce8aa48f7f1824857439d873a2a823dec11f20451e966ce81c51b491d961e7860d236d1b7e3e087bf1f390e761ce83310dbd1cbe3ee87df08d51b7e2fb8191200a1bbc2dd83cf235e276c161918f15890fc619b8374873b02241ce915311722afc4ab808914fa0a34544811d0dbe0b0c15a8ac7152a16d412b82210dda0fc236fc9571512047455f8425230e27740608a95056e407c563439d873a2a82294c34b07690e76294841d0a521b7c1ce43f38f4a1ef21cec60d084a17dc044809d12aa21844a187650ece246c44a85050326028c7ce828d12960e741a583f3059613e42fe86c51fca2544172861d02360ee236fc0890cba274414691848cbb0f3c329c60d215d14a629482c3056a194c73b89568ca714a415a82c30cba17dc04484f90dbe2af453d895322ae2b0428282cb051a194a36fc6df10c225344ac8947032616d42a786988dbf1834542828d115e45d451845298a52197632e895722062afa32ece6b0fb22aba294c65d051a14a445c8957157e2774544819301fa047421c45298cba0a340448529116a29ec4a989d9150e063c05182cb01fa1f0c08e85e90c0a04dc560863f0c3a050c15b8a908a531834294891b13ae274c0c891b88a53183436f894d128a14a421d46df9c3a1cbc36f48af915e29da32ec089112a454c8ab87d90cba274244ad1551261197607e818d0c1a401476086f10cba1ca4397854f0b32075c44a51a18c0a46822fbc5f7129146860c691b09f13050c7ae4d9383220f2c08187348bef17dc04482931ce917de6c980890bee1164288845f1f113f7607e8257026e3f7463450af81fa46ca7abc18901fa45ca2fbc5f7082a17dc2078f57013a159456385f71566154408191ab15013d5e2fb84170bee10542fb809d0aca103c04e90370226464c540c5111bd6145c8d445f7a342022404e8f5705860ad42b2825f0bee29f455f8a89158e2a540c8811d0b6a095c11086ed1fed17de15a82c3011213e430585f7056a0b0c1e78191189a2a2c540854d0b6a1a627abcaa523422a848c28a83079e182c8574e77957e2acc5638a95190315443a2c5b50e8917de53d8a91150e2b0473b82cb04ae16d408e8573190217da542d10303222a1455a91b915152a16212854d22ea2a147ab8a8e8f872abc4ec8a871cd61f0a8dcc11d0ae646728dbc191236146d67cd8598a367062421f86f10dde190c2dd8f9f9f3e04da8d8c54d14ff29fc21f51af832203f40ad816f087146b639985d49ecf415c0a18f66a357105c08951a99bd2469e24b84caa34302241468e749f4b064407e859d087605bc7d24d938112364a6efc3e91e2d1b2e1eb8fbe8ce318142a5859684fb1cb439386cb0d220c5c338827c811302242838aa28233377c1b08dd28113046414980889c37379428b8de28113386c1978088a07f2a944a48a99879a2a6a3e1c11d0ae606248ce40899292141c70d8119051a02243e183cd081e2a6a3e1c1190a1a13e454c8515115a0a342158949150604743e182c3056e275481f8a8c8aef1ca42bb854320714676081854f22e525462fd813f028a25441a883fea2ef0f647df50af823a06448574fbf869639f61da83b1024e0bea5a1c2d905ae0ec254ec1a105b214fc23546df9172313445443ef878a2a721cec4250bf613e44a5894510c2253c16481230ae6064c05283c3087e2d0c37886ed0dbe1bec30e839d07de04fc19b83ff12a1386e6fd81188fb339ac881894c8fab1d943b3846a8fa71f643ed846a8db71f4c3ea846a86330c645aa45778aee048c2fd85fd0dbe1a548ce45e584d6386a2cec3cb032203fc7df843a87bb368c0e28d98827b040c09e416b83a2390a08cc59d222202c4283850b013a17f436d84cf0f923dc408c8aa10bca05ac1ee85570b5505ae2868a99085628842838aa312920a5455284b50c1605ac73e8413153a2aa44ea416b89f20eec1eb8a9d0ae21cac2cd816b03121c9c37d89d5056a0b0c54685b5154d17962f2859c823302742ce91110f923dc428581190a0e2a8c4a484cf0db617f43079177051e155c54185ab023a0eec2f28ff0a2ef25240c8860f14420a5455284b5079e401437887290b3615c454e834b218d44460cf819d200d1d5e3ab91109cfb180409489ad1e2e061c16b834b020206747b846db8a0e2a8c8d0859d013a141c284850b0bfa288426789490f921f1454d811908d6040c2f291a51cfa0a3c54186db22ee16ac1e085330762) (q (ReplayFast.packedGroup 6 0x197404482b713c6106c306829f13cd09ce0b3827b04e6185c198808913da0ad428a83008c2f059c32e8aec84e709ec0b384f904e6185c344868f0a0a1b2c58489eb15ee2b4430282b5085615cc2048adf0b6e2c0a365c76523011a3e58289ed161a2b4c21281910c1a0f3c15a82c90ae62b842da87d90df91a2630b8aed0aee460230bc089051a185c4618245146d185e1e78089051a463c51e8245119115de1e791a084e709ec0b384f904e615dc2828617079a1a244618b0915a2063c302854b0d951a261e6860d0d11185e4608afb0fce1fa45808acd15ea0f3c7a74577960a2c3457e861715a509ce0b380890d1e0a342bb8245118609cc46445778aee28da347c8c1048a0a3451a459d8c1a167213dc167011208f4578827b082a09ec0b38089047a21f4347828d0586022411e889513d6267662689e0912b0a34044823d056e225456f8ad122d6050c0a44895851a022411e913e90fb059c0448247047a09ec161860b146e27141e790ae84f7059c044823d04f62bc23eec40f15cd145627181fe84f709ec0b3832f0a2909ee0b38089047a09ec347c3cf15d909ee3058089047a091c3478a3716120a345688573023a15342cb87270d2209ec8b582b51eae27aa347ce75051a022411e917f0322182c04487dd087d1a260c8917523722b5a2bbca3522ea28f228acd7d011109f608f857111d1082e2b8811f213e166a0b3c27d0a0e14540b3857702ce145413e820b082e26e22bbc417136d082e044824702ce0b0c15a851504fa143427c84170c16266449d9109137625fc215828d09da16d44b9900f0ba5059e28a827d0a0e059c4db840f0a0e14540b3892b04fa26dc4de89a30a9e041c20a85770111059e28a827d0112091c43e8167081e0adc28684f91372266449d897f0c1610ac14689730ae616dc20389b082cf21f415b8089048e145413e8415137224a449d89a112fe0a342a78107028625cc13882570d1e1a2432a86910d3631a414c81670416055a43ec51504fa21f4207898c90fb21f428a827d01120cbc44a4959820e248244ac92922122684083857690fb141c43e8515131d21f644a851584fa141c28a887d175e105c283827d0a2a21f45d784150a0e285c07e827d175e0224207894b976a2e7c2a88576921b014c095487d921a0cbc43e490d84fa14545bc487d8112092428a88f4829303f408e8189026e052432082150d1609ba28ac515129609f420b85070a1a2e34215895716460a3443e890c92af04748a6494b9296103c4a585150a0e105447c4951856e2cd24a5c27d0a0e14545bb48af8c0a22ba4a2c217042a350a47cc0891416026c2bbc1130ace351228ac5150aee21f4146827d056a0b0c305850d09f2105c13bcb3316f62c645a982c704ed21f615a850901123cdc180899d228915de43e857704fa23e248dc0fd020627ca47cc2b70c1623e420a850d09f22ccc58c8b530ae610ac2db840716dd23e63058415163228045af8573023a0624474c3cd233922be0c483cd01fe152c1f9487d90fa027428391a70112103c089856722362d944fd84ed0a9a03f46f5487d8aee1454888860b04fa027443e850b0a1a17f44138b1914022dec7b88573023a062407e854d22e60eec7df89b490fb09f41f481130ace20ac5af457784fa0a3443e84150aed21f604e808904fa15dc28391a7048e103c089856714c2446c8be8a808aef02241238a508a2b0224124827d0a1a13e428a82c3056a21f414688af0826092448d8249119a15cc30588e911ee23ac47c88da8a2b09f44a28515011215dc15b84110c1609244a3854112370f344754541823a150448d8883111231a42a781030d261a2c1384947849223322bbc27d013a141c8d389450a2a022420782490226159c88d888901fa15da28ac50d0a2925160448247051a354248dc54104ae220a47cc42b220219c2457c2c30c1623e44698911085615cc2768e3e8aef2404089856709da15346f54541831204742b980fd233a04dc46e863f04ae465a28ac60b0112092427c88f911a62234215818901fa14541e688fd226210144834515823a15cc8ce83f311fa153420d891084fb14544c885150a0e263c04e8515115e022412389352222142c28685fd0ee63dc413e83bb1df640ec7df898884fb44443b98f71051a25c430680b10a16180479b807300ea26948038101030e09f40958989004615dc7f690530de20adc4908cab132509f64b885730ee614344c2860d084a087c2fd84f90bfa0e3c1a98f0504fa07e42cb825d12f6150c2a785b70a82261c1a4898a915f141c28a898f0a2a2256044824910d1145644a850716fa14548888895115e0a34307850d0a1602742fe8b1d106204747b8891b00c63ee47f883bb1df640ec8cc8b6a92373cdc28ac8950a2922be044824714a9225644a80890162180479b80631dda046c0c3810104560c0244ac507112a22bc1468e2e915f141c44a912101112256044824910fa0a348b7487d9cfe02222cec59d02de21f23eec6ef0e3e1bc439487dc853f064480286ed0d361bc4394868d079e153c08191190b2e1cd410485eb053d21f607f8fa88fbb13b482747d9823a15cc7a5427d8e5a1bd421f816902ce09f2339cd4921c90d1e1a386728eab453c1238249114909ce0c88609079610fc377871f0de21a34081855121de085c139425b8796) (ReplayFast.packedGroup 6 0xd741c643159df60c541e68b5e844f244c447891507e62352055c0ab044d1f8e12b8f6685e70cc4179439d81fa16d41ce42218b6a0884393468984ae1a22287c60101da43ca179c50f00ea04fc15f828d0566078410e88f90eb2060c01187e304ba21f4197813f05660b0415f82f3125626f44df8981136e181432742f3827e0acc16082bf05e623ec5de83250c9216dc2b248fb8a2e26344c9904b12410bce4dc892d13820bcc4c1487d865e04fc159821d11f2046c16082bf00c623ec894887d1dda28445d883f3164523ee09f82b3043a23e408d81e505820afc03184f911f6182c776832504ed23ee47d8a13168e2ecc0c480fd1fea3db409a48fb8c1e2e0459b864f140923e630087591f56230604687588a33064428c489d893e0bfa44bce4d112b366c1358e1e910f14d4130487d975e26f450b87bf176921ee1348dc68ed344bc70d82670ed121ae0198f3290c711e4843415f80ba057a412c34d07691fa68a48e428fcf3b541348eae8fc7180477947c3879a0f1c5ad476b930e26241df89908ed33aec28b8ebc8eb3138c1024753935a1b2a3a8c483234d1d3e30791b28e9b127c17b45b7889a16da287c331027e087427183250a1d1b2e81e90428d1f2d0c8cf468981fa3d9a33ac9951df62e72199c5350665185e0cf821c8a1f143c30b84a103c5185e2fd860118e2469c2dbc44f0a1d057e2fd860102bd15be300822b045a19d21cccf2b22410d463008515231a3c8213dc0f10546097202dc05b05f508e6344823b22c908262718200836b095c2b74167811a061a0afcf83038105260c6815e827f02240a48167027e08f44af413f829204fc4c74149827e02240da823904f608240a4835114d5052610482c30732082409f827b01120a3430b82b7142e2ca45a58baf0286095c88e814887331054104c16704120ad428a834f86020222104c13f04f602241048bb5142e03f44a5840f175e44743df42098412103c09f827b11f10d2e5b18551170104fe198813e86672a741c64315996e2de214dc18901fa17da0dac1b502ce09ec57741b5836a059c57841e781fe18241e591b2836b04fc1998208827f02240da813f047621dc0f3829b082a21ca14dc2c310ba0adc43381432066106c43641e7827e06d4044823b047a21d411c885f10ee21e40f3885d05360cb443941e790f21814282886b08560b2c27c82b510ce0a342da81e710ca15cc6b0429b836a022409f823b10ee181411e88750a0a21ac215809d0e9a1d3c7ce823910be0b2c27c85fd031a0a3443291a10ae60c541dd83c310da21bc202834b076a21c408d81450b6642f209fc167036a25ac09f8967082a0a6c20b891c853725b4431818b081e258c08384030bee259209fc09d0112218c1248969048a24cc09f82c3041b247415b895d028640cc20d8962827f14144b0860d085613e44b6813f123a0ad44ae828d12b615cc2db840d12c904fe0c987690ed63e742fd80931956057c37785bb0b260e644b2813f07fe0d3c0838962836b059c13d868f041a43a4196868f02ce083404486cb047609ec87489170a0a23ec8ca89b3036a224415a88e5051a16d40f388d7023a095c14d840d0d4224240a38cba836b1a3c10680890d9608ec48b890f0c1206d447f83cb1f4906d6044823b121e26cc202890922d208640da46cb82ce09ec347820d21d202248ca832d02ce4502347c16706a210544d9868f160e02248ca82c313de03f41468ad5023a10e420d8afe8d1f0d440448657847623d221cc3cb08710d4620a8208841b0224106823b11ee02741048089041a08ec365868f0cae0a3420b83508caf140c28285fd079a0f1c3ad875911d6195c47643518596103c302850509f2159c08987c30ae60fcc88b87510ea6221c44487271f3a10ac41586910df60f945ca85b304aa222c1a88c668f87220448d81890bee100c46846cb8112083411d827b11e51a3e044820d047608e4104816722b2105c43d818901fa17dc201889c8d1322fc1228a32841b082413d8167013a0834577841713ca140c28285fd0d121a3c1e387e50fc6195c574468f95962bcc1f9c0fd031218142a683f28d132b2c57388af15e5197656b85f7159d083614681670112083412288be841b02244509161112d082632e816704120adc28a861705860834044809d14021a3c3448b328d1f140c28285fd07760f344da8e7d104e2d7c412834b1f391a260f380fd08361a3a32ec16704120b0c10686890cba31344f8468f82260fa46d44689856e1454161808904720a3432e89c703ce1a24081841b13951a2620d81131b1a085c6d5461784120b0c044820d047209ec15b861714ca28445a2828d03ce050c5918257172a414414c4617879e18340c882c30472185c1398b1a8c2f0f3c306828d215e273a104c617041a08241988089047623c230bc2090112083411c827b02ce4124532828d1646185c4ab842b064a2e3230bc27b176215343028a11031203f489483f2841319740b386170a2a0b143b2841d079e462c044856707d239ec1048e468c2f0ad43b28a06853f15343068a7e84e71f643e1420d84e60b0c0b38089053e27ac0c480fd041a2b4408e82b715be45ac0a18c690d2e1a4c32a868b02ae0854137420d82ce0a7c13982c313d603f4044828d056e28dc28a81a30836044c6c6820d1b350a7e13982c302ce))) (q (q (ReplayFast.packedGroup 6 0x212251ad10f09ed28c600d80b5037e13da50cc06716a914de29d85370c05285e05a8202942b3dec24d805b00c213da509c49d037d284630285b51fea3c042ea49f98a6214bc30149f583ba3e824f9c5a5233527a60c5809302b9278e085810d1d99198630485510b6a198421b49df8afa15ec23549dd8afe0f642d549dba1ae3c44869439f823e0f1c1cf49d98c1e064c21f40719a7a09ac6a6406f8afe0eda000c071000201ba4ebc44d08a239f45df835b13a7007417d474d85ee1d344e8c4a30c05271e63884ca937729844dd434b8696153c2a68b649383406411b850d0e9926f6830802b1d9a015411b49bb94be1544537494b8a660d5246bc45909950dc64a588d706e11f163e287c9005526e622c805a936b062c0498fea936717ec29149b1825226b478b8961226516e626184bf0b71268e26084c50b7101a603480a88653012c28b846f03ae0ca24ccc031193d26062398dc4851303b4144420f8602083a47cc4e311f1238624088e08a53160c294497f89fe3f924bec4e31e510d4e2c1835292ef00d4649497388f6332a4b0c4a7226d2206440893e92bb43ec6d0910492af3c7416d4211802a007403d420f9dfe08446b1820f1add253e4a68aaf078a2ab24a5c37106da0dbc6dd4933877a0f2c4a7401f802e007c03d492d8e4a37341b783611bc118963128b9a9253383c75181c91cb1244625a8aa89217242c46cc8d91b39242e1b383731b2924263058ef491cb12840dd46258c4a268c33ec3bd135518961e5862483d7138433e81ea91a3239446848fb8782298a47cc4a11ff9084677f82111ac510e64738d3881ff063407f843891cf346c0ea8e1291cb35946858cf091c70d8472048e188f211cc72448df88ea11ec2408ed691bb3bac23f84811d2523661b48e4091af3a9c1b98db486e33a4c74683711b5d234646b8d1911a233ca46bc8d71ea237b246bc1d5038e396a469c6a90d6a0c2a468c1d50392340a467cd171cb223160e38e0e9187431c1f348c19a2e383c0ea8ea2915f2d9c1e0898c9127295452883c31499224652a8a51079e24d2447c04b00923572446c04b00923952445c53f126518ae23f862a8107137410980832006025a441c4791db122063078b248f8705140a18b308ed71dac3e18b6307822daa25dc145097521fe77d831513191d9674689011c1d1c5e1db86ca8e071c5c28d462b841e18aa380c38707d11a8e50083cf12411a3655083cf129119761f4834d07cd193e07a838c8be732ac3518ff48b631a3413845af8c1a0f0c875838289f3180427182051182022c0c3429d98d205bc14e41798a960f2434c400d827e0afc09f82c102f20cb400642f3823a030213bc25702f61a8482b400d82f2141409f800d04ee26e44cc896708560b2c15989bb125213e44bf82f3051a25ca179c5b50c0a15cc12b87010d3a415a13bc13f02f20bcc00685af0a0a2de430284f905660a3413b4087878e15c408f80868b5f04fc2828a15172210ac14680fd164e047406082b316910bce00682f311e100360bc813f0be626c44c9865d0a0a144449086090326070c27c864f0eca02944bb82d119561bbc38f8f770b6216bc2f5904b0a9a1bc439486090706441c246846f21561c0c3098663001a0bc23b2c2b312f91976304813f12ae24b22f9c5f30eca17cc1468e788be717cc5c09167140917ce179890911ee15dc44245d9823e41cc81c4179827e0afc1468178844f183c571864f161d08861eb901a82f30bcc09f84f905660b0411082270bb223ec16485730be624ac4c089bf04ae16d430281788be7090c48e895d12da095c2da90570d3646422ecc18f0be617644fa8b2b01fa15dc2fb8b2308062c822ecc18f048627845648ad701fa050c32e857715a2100456685d91eb917ce27c82c90ae617cc43f8a1913f2181412b85b5172a1a4c34a869d0dfa05cc14e487f831e03f41ce8b4d115e31342fb8b3d168a10045a0439d81fa04741ce45f3823a15cc0c784f90c16090c2f989e311d231344f389eb080245b44f445f38486063c2f988af189a03f42a685f710fe17640ad814315b6100456e487f95be45ac1389013172917ce08e8ae501fa0e7612b814301822e542f78cf50d25089e47c822712962ca2113c18f044e090c50b8b4b0d122ed2113c11d15c627bc587825701fa415c060869f0be645ea110c4f91122088443a886510ba219c43c860b059215cc12b85b502f3415c34f869d0d2a1c040bc8c6884432244110888111b206244b080fd11a617dc46884010226159c11388cf077620aa110c8910442223c46288e3073a2452110c4f9112215cc3058221079e0f3443f888d11262224441840122da222a449c18901fa17642fb815b0286237420088de911b15cc88f88e7080245b4485487f92222384446839d1185088608e88910ae6235c43f88931106445c12b822091af0fcc0c4811d1fba239a448c8f911ae22444728983122d26c6179886893430f1c81c499584862bea4c1c1890d11258e82a898892c306441e7860d2362313446c49578c9e0acc4c1494b84862b52499c0f506b524062408f3e9197062c3f145418a9a153c4804227844e182c2a08881119e236446581890bb23e2248dc18901fa42b2487d1a116fd242617988f4873b15341ce48fb92ea090c4ad48f9937a25ac121887691ab422c036487d880a) (ReplayFast.packedGroup 6 0x208a0aec75b012633743db828d02ba09246b784ed106d0576049815505b220fc400815d10aa1714162415d85920294215818b028a0574326861d023a1e023dbc75b01261edc1248d4b1ade13b40d187ba8f6f35fc3db43ff85820ffc0128461056e1f56101820e87ff1d6c20a815507fe3374232845308c2116c36d8d81051a0a4c3e087d3189a1f526c0c45b08c2114c23286db0fae062c3d3824b08ca114c230845b0f961f5c3ea87a7014a3d4c7ac45df81fa0caa1ffc46107fe0adc6c943ff804a118416c82b70bbe080c6c083ff1f8536863ff90c7109d366615f82b5142d365614e876c9b273ecc0ee8a169b231fcc3b7881307e620526c6c793218e1e6a6c2c60b096a1caa6c0c02900420094230845b142e080c0a981bf1f8606140c182871f6135fe12280930346352a6b2c42b04ae1e8c01480190f1a043c08e80fd018236b26afc57f1685351e083855122e1337628682d701720c7a65bc2d705b2047408f8cac8e0b02e43824cad8ff2431c4214c53889a116425f8b2897530a3c7d74b23802a004c0b18152938b186c629823693030c9453f41ed83da29fc192807c83db07b402b861b18a608dc058807c83db07b403e45e7848222fa19dc53706b5052e0a582ab1ec107b62f381ec861710741f441ed83da260409f830b0a460cea4c0c1ed027e0c2c4b08b9d0612148c79245e792c207b402b82110bce0c9415990f118a60a545d48bae86770cec52946d1847a2712314c9c918c6291219dd13b14410cae0c68fa6861707b4269832b206107b60f68325206107b60f6833b06160874510433b86020c2e817830b00ae3e142f382d30c050c2e251857f21010b4e27282a9040907b64b08057173a0c2416981ed196d0c2610c8cd485a700b403d41ed92c22e7404280bb197607b404b8445090e18a47dc86b5061a0c220f6cb9d010a034c02b8f850176179c04b862f0d6607b44c082d3038a1204170835f061639bc1b98b231b450c2e2d389f90b3e24a4301836109ca0aa42ee8e6907ee172a169c057173a260416e8cdd12523df42d38d9906e6392a0f6c0850176025c31786b30c520b744c086b50da202141698cad032a07142408e4f09c207b4331830b052e096419d8e610e9239a2656ce011c3237da5cecb9d038a32b25cecd5f03a6351a530ca6117391e166f38d9704d2370a1a3c3470f09358e505810712553586227909a9abb298c3014d519c4a38ec1b48d96974f0f2c5d34d4d824a3342470c53306b520962bf882491bf237c4708e2908de389a6a4c5550ab611aa6a2d11512a9350e1a6838c947728ec12188a29a1b15fc685c589052934266848de506da37aa684c36f06e63ba2681c9a71afe0d9c6c24cf585b6123c8474cf1894615fc17f4cdd86be0d841b78e3d20e2366266accd5039a074c6fc4cd59c9207147364cd18afe0ed2665c38b07d932ee65d8df1039a389a65dc1d3038a399265bccb703a607147334cb79c6e07346f94b9788be2e5a656c1cd1aad327e239848f1f210036283800c873f0f1c08f8d0d073d324e058823698fb157c4ee4c69832632ba633c0890a452ece51088ad00ce25225d7c58922c52e9674582671b752e765a08e2a972f07c47b94b8d88b211442654b89837e3de402c8234970704748518b9496d7113c22f856a9337004c7f0464783aa191a373c06913f11b562188ffe887f116422884d0835f14e4132416981ca0452068c2a304c901ae02581cb092a01ac4cd81ae8197032c0b480d086ef10fc1bb86d50ddd0fd621e86e707e92d360d18cf2969729fc4d64b4984d638525a3c0b1200e08d40c3850b01c52d1622684590ad5089605c85372121059e0fe808b02cd033e12581a9014613f41128fe7019d15d6033818f01fa15d475b4b258c1e2c944ec435587ee0d5204acfe301292d065308eb504ce37524d3c36106da36021dfc9a7077e0f344d749a7972e0f1c4d34b3d88ae113c2664b0196023b12595c457089e132a594cf9d0a452c9e0118013021d2c8e0728c7c823304646f28ed306d23b9208cc11906de0d947674b2187223cd2587c43108662b92581c39120dd2c0676f83671db52bfe2ae85aa95fb2bf46e483671b812bf61b983691d7123160e588c4939f11d40ea8c171ff6432a34fc93d01fa273a14ec2570b6a18142a691ad0d221a6c14e45b184ae415c08385b10d3d17b60c686988a37174c2f6851a95ef15fc1d8455f8abe155c2354af58a16180a574ccd519ba09a46684ae589360bda0a7c40b171105360a7814c95c340ac2ea4add8906132a56dca0101fa2632569d0211fad05360a6802a8b93103c5c143ff82fe0ffa2e2c1510b9117062e085c508d5126624c858308d52b366568ac980760c1c35e82de958b109c212840d082e2dba554c5510d812a7617086e107a10c1e2158427060d2a661c08f8e9523109c2148525067d2a2e213842906ce14941718f8b067d0c16215842709b60c12183c085060d2a1e309906e83d712048614199833207aa395c18f00ce1caa53fc06114fd2a1626184bf08d52a065d281c094c3298413682691b7929fe25382fa92531d5c4944a77954e15345524a6f8b0a0eda532c2d9069a3b32531c2a9204929866c8826b1c2d285e28384f7142e08ca51bc457089e134242dc53904bd212e4e4806712412126424884b0a9e216a424c5510a9a)) (q (ReplayFast.packedGroup 6 0x11a42b583be88d3025c08885e1003200a408b846504ee1f343cc8777057603f413187848223106c232802908a6006416c81110aca14b2088c2bd08ca00a423485690716373c1338eaf04c20a44088456985b200a400c852c88d311a4480452d821e0e32234c1c3057a0446010801900f5025e71284691c6a35540428e2502220b74359862f012e02ec35486b50a5a391420790ed21a6144418683348a5b2074088c02900320b641af81111aa111a601d8d54872b00cc23d8f2d1ddd0af615e82d908d21194014845300320e5420d841f103a15a408b8724872b0af4418846908ca114c41b85650a9a3b5215ec4691c4a0e5414882bc872b11a469483950f5a07447124469810e0e540148021004a118400c84690f8a08046ff4469872a00a400c820705660afc16088070f2e20dc296875b08d224043b9810f225914b61978c63104d11a611f83ff810e1f921dfc27710390af623280290fea0984757826904ce095c76a8dcf100e0e2c232802908a600642b582bd022d0e567078d17077e1194229839507fe3a141338db5071617842b543ff88ca00a41468260872b0064753826904da3a141ca8db4877f0084229845b0f5a383c46281d51cb23a8c7d090cf0b4a3a141348ea6862344d40e286d885cf120477742cda01201b213bc2d91b9a3b540cccde706d23b9a0aec805218e2142091c3bb1259021e13b808702460064010815d052601ec79b415d906211942298565003200a4087815d05660b5c16c83ff109206643cc876304fa3e544158103218e0a341f1878f065a36740e891a50f3d0666424846508a6159415982d705b2066440a880b0ede181408383cd03123bd46c890c71019066623280290566098c0cc82cd1b2a1e32166c143031203f46e482570ff220142da86051a8d06660a182c708ca00a4159826319ba087c16b82d9218e05640cc818901fa376c61082cd108221441df83110f790b3607e8189028616d43028d471dea210a0ccca6105ae0564103846508a61184166845b05b21e343ba89870ef2041c57e88d905ce28446f08ddb0a5a12040cc43ff88ca114c2b280190052043c0ae82b31f320eec1ff87630f1a1dbc2da854d0bda103c3bf43ff88ca114c2b280190052043c7cc83bb02ba0acc0108f3700c601ec146827d01fa364409c829f828619042dd901684fb1e543d1829d0f25057614f80b104fa057411b429f816209f411b801921fa3cda13ec02100323cdc03d827d0ade17f40148021051a0a4c0958b4307761fd44188797106e0fcc3b9427d816208c4283845b1e6e083c03181db134a1e443e787a70fae1f7c14786070ece24443ed42778246021c20582b7004a118416082031faa18040588fed0052116c0a9818721fe05760ed8f368247021c15f812301620094230905302ba3f5415a820282bb17f430085fb050a058c7d841238162009422d82bf20a6269479b40878246021c0ae8797082e337419a415d84ea141c196815d04ee1e743c78763189a417c3d0427788c20afc15a8a171b2611a20aec02108c2116c0e181bf1b32008422d81c3037e0064232802904c21d6c3b18f8d052a043c03388d10b4a2d520adc60b02b5021e091808682b7029427d824b096a18ea043c02508c2021c3b182b5057e080c107876682770a1c0df4087810e04ec0ae828f02b5057616187a08277021c3ad818f05ae0b640ad90c7051a0b0c3cd878f023e0f1c033813b0c861bc4657879d065a10443cf91a50f31056e1618792810f1d6c66e846508a6056c0ae858d0aca09dc043828d0f261f040128461056a1f52043c58d1f1a0a54302818f05ae0b64863808700ce1e3c3d983c704fa0a7c3d884130f69021e2a6846500520b5c5ef8d311a5e34040ca808703461e3c0b282b50f91021e16687cb0f9e0c3c0434277831e337416b82d910821f7c40280a5218e0a3442887bb023e0f1c033824502763f34322415d82ba0a34149880282bb056c3ad8f8d02ba019c13b876082bb05743dc8277851e1ea20aec15d048a2d320aec7c1051e1f6a0adc2b302b60afc3ca415b82b60a3c0ae82bf0f4105760ad82d705b2431c0ae82bf0f4505762da86050a9a3ddc39c8729057e26843cd415b857e1e4a091c75b19ba1194014801905ae0b640aa818b07fe0574159812304ee098c08786890f561fdc3f9842b014a03f416381430b6a056c32686550c3a1cf408d811f1eee1fec401857f07711eae232818b19ba114c16b82d9218e0a341478f8d0aca202403387610f5e1eac3d983c708560294163814301fa1ef2404c01902aa00a408784650f93098c5aa468988ca114c402828d051e3e343dd8565143109de091815d05661d6c66e802908ca09d4132815504ee21046b2881484ef062c13b88090856029432d8145101e100c202881103ce202a32dc11d0592196c80b427783161a22091c75b19ba048c052877482470574159875b02461db41468f8d0ede050c3c685b503160554232802908a60064131810f051e1e1c2b286050a9a2d5457080c5174a3852091ccdd04ee0acc09181430edd09de215877482470acc164818b0f1a1dbc13b846508a6118422d82d705b2046c0918779077215fc14e878682bb05743e44801823e0f147f8415d82ba0cb43ad8827031620dc0498cab0dde16ec7e585930f6d1df63be85c50edd1ede16c88070b8a) (ReplayFast.packedGroup 6 0x5e60c9817885af16d416b43f5828a06341fa46a5842e24022c1c3b1135a160c13042efa14a0bba34cc40702a513fe7128cfb006a39148768e34815713fc0554671806242ea24fc49f13a1006600c8d488c9b0064629463b80322e5a30bc01918f9157e00c855e8b8300642e04499803212622f6c0191651053600c814c8baf00644de45d58032278a2e3c019134516e600c85b88b0300644ef456f80322a122b6c0191ee1152e00c901089df00647b944d580323c12254c0190ad900ae00c802a88d7006423544678b020f644d8437b8f8e0dea22dc45b1df111960d1895c80e301c46ad435d8a760fdc1ae4463842a085c6bc445b842a085c6c4445596923812199c451066504f61e6813c88a700ec16e41eb808207aa1a8c56f06a10c3e2bd830e85cf010417343ff87b220921aac53b06a9034607880d087bf00640cf8ecc877f181482743998c12175a199c45906650d462718350864f081c1cc430f88b245da16cc47909dd0b5e0a18d46859b0f24768419f88ce1154231845d033e083c30b873e857b03f413ec067027109de0c7806702690666149807c82bb12740ef8f8682470f640374117891e11d40e484bc822b17f42d540978afa12a2043cdcd0e4a048c0cc40258032170c2e38a84804304a42c4844b135900660128293010e1eb4010845b037e009431d8021003201ec15e85a911a1021e1478024805300d4166402580521e5c31d8831012e209c04387b707fe1bbc2dd818d004a135440e4029883e00a204bc415005320dc01485b3010e1eda014c63b08ca114c0128563077e20c42a5802902ba025c13b8117061e181421582d705b2175439986fb0ae6045486387f4822b18ec0108019022a0af4197807882bb110466241178c760b5c16c8441160100a61df88310a96181401482770856021c16c88110ede1e6c2e288530b661754399832709fe1d8208ac02507c900a631d8831077e057408b86f10e5209f404382d9005204543f985c50ffa416c15a8792822b15cc3384029886a0b5c16c90c7077e119422980250ac618ec014801907c604520aec27d106218ec08b86f10e52057213bc3bf106209dc3b38827106e021c3db863b1062045c377871f0c1a16cc2ea43bf804a207213ec025109109de2a58836822f183421b40978c7611047714087810e105c41880250d321e6423284530eb6158c14b863b0052006416b82d9022e09dc13e90c707c9021e39e85b50d3220c401280870f3a1e642a585ec810f009440e840d10621cf42a58087012e1d1436d40978b6a152c302863b0baa1ce43948670810f1cf44188087053a1ffa043c8310e7a18142da82c7004a18ec16b82d9218e1e540438735108a025c41c83df0dfe13fc1df43df8dea10da04bc63b19ba0c9419187eb0eba211c4ec84fd1e8d021e16b82d9218e1e54418873d0c0a16d42328453004a1d6c2b182c70a96021c427879b10a61bdc19c86a51dc23b7437f830f0c9a20f41918856810f1cf4418854b05ae0b6486382750c0a16d436e884d028e025c2ea8733010e1a6c7f9878e812f009431d83df012d1b763ca873d10621b742b8854b0c0a16d40bc85d503261ccc3af808720c60c943f784ff10751cf63ad88368d331d6c41b80250e7a1ddc39e8735106218142da8143058e00940c48cb7010e1fac34c88390e860c94051875c8e8718ec3a1832110891a6621586988e7b20c42a586050b6a175439e86550e721ca40a1863b202e1b6c2cb47678642205a3adc4150eb51cd6418802505ae0b6439a475b904e009440e841f0f2e20c431d818d0eb60ffa3b1c18d08761d6e37785bb1f111cd62b88573195912ee07e84ba88c3064439a43ff8c1a10ea1c1cfbd195d009620d8025106d0c9e16c86fb20c616cc3ad402587fe0b2c31d8025040e025c232845308c2116c3b187870db6181488b87270ece1dfc1eb877908520c9c37d906307050c9e27e84ff0f020c9c3ba47678c761b6c88b872d0dea181421b47638ece1db43c68191083a181431d876321d6445a3c6c767083a103c3ce476d883a1e823b3c46508a6159401283ff043e1d9c6ee8831003200a40aa810f01fa062414a82750c0a15346dd8ef50f4a1e323b3c63b0f7e03f40c48207012e0a343b386050a9a0fcc77a87ff07ae1fea3b3c8030fc60acc40943838b660e0a36dc46508a6118422d82d705b215c42b98779218e1db2012c46508a618ec230845b083a00943b387d30f2246840c480fd0db617dc20087d0804b009423080870402083a3cdc2d705b215c42b98da08f2b10a4213884c8efb13b486b438385b21df20aec60d0c760b5c16c8597070615cc0ae478f85ae0b643f090c70fd91e3616b82d90f66431c3d4476385ae0b642b885731b191a6627f90bc8bdb18ec2f6869903221d8a1eac3d50ee71b8416e476f85961d8604387f08eb7214c2e288108db30874344c2b3040918ee344863b104d193627d84fd107a33743f8463b8c761932344c64d081e1dcc1e0881c8c9b20841dd8d5f0c9a1dcc41383cf10611936207881d0776357c3b983cd1061033e03380ce8c770f143b94569838e071468841818302180a08ac11504ed14b66818d7688d3059408743bf810e1faa088c6bd21a5025e04b841f08ca114c088841d0ad5044620e80290032045413b82bf0f99025e04b84650052114c00c8111022e))))) (q (q (q (ReplayFast.packedGroup 6 0x71c10f8dbf034a081c40f8c5a8017013c034839701ae0d14005810901c2059406d410981522c0c5e840e181ae01a45908345009e0e5c00581eb01c2024463a83c31891038606b8069068a013c1cb800b01b700f464d826d1821002e1c8803d08620d84005838d16b5002e1b08041209a1aa43678b21072207ac07c81650122036c292834300160bc438580a901c22f3c1e1878c81c30e441b08041209a1aa436785250686002c178870b0152038419f86af0dc61c4c590848103d610b42188109026606141e181dd177606542c6854d079e11941608baa832b0bc42498491084606520c2c2f1092612442118bb9030a06561e885530b6618241744185885a10c42c6854d079e1cfc5d54109872210b421889a9124a3dbc2c7832a81b700f40f58c8317c2315c58183c30151035e1cb804f0c261aa406b83ed090e0d7c86040d78d6e1b8c30c86bb0c7a01a41c88397032a0b44027803d085a10c421980db01ae308c5f080dd06ca04c401881090096003c1a183411352265c7b783030a5618341fa40d78d6e18641c88601030a09b423f852506c62f1427a834301ae07a4604827f03ba09746228f7883d3012c01986bb0cda187c35c819505a212540e3865f035a3bbc26b821f03d2081c8af8c0a890f1aec336861f0d720654168803d03d603e40b2809119362f4463a847f0a4a00cc0258bf1000a0f0c6248495038e197c0d68eef09ae087c0f4820722be31621cbcc3100d2013c5e3834518720e440f58c2d007a310c29389770d52184c3678b2116061cf461280a9180e0e4e1e18165012104665d08bd30f3e02a42c8811681cf2fa43cf800480d307ac63d8069183605940278bd918760fb4048835f17f6324400283c318a2071c308404f83d6039c0278c7b183603a40b28798809f0464073803d08660e4c06d842f1846301c27a836320621dbc6098c09009e12546088041219a41321c9c345007a07ac0b2804307da043c19e835f01ae320c6168c7918ea149423f839682330d1401e81eb086604640b28043067a320c6168c7918f631d43ba8391008240c43908bc10152121c0e485911e2504660738c1b007a10cc21784f5072240c460940e7868a00f421980f90ebe01a40739031071a04641c88ca704da30ca08cc03d068a1d7c1b2867681cf00f42ff85ab0f2201a601e8cc704da30ea01ec0e7217e17843c4803d02321cd405480690e1630e461d8c3106d200fc23982e10d521acc35586130c4e18545908c3307261c84226877e87271de45e3875d0ce104660f58c2d007b00f4310806901521e241c990bf01ce072423a84bd02322f0c5fd81311332188c3b6411983921c245ee8119198604c482c47098436240225ecbd117e2324464b813112e63cbc3b6403d8c4201a405481c9217e039c01e8bf1191a324425e844d0e42325c642897317b62c8225ec03d03d631d45f88621015201a40e484750e1617845a8858d097a1c2433680fb18c100f63108069015207243c490bf01ce00f465c83690c231ddc6df403d8c4201a405481c908ea1e2401e85e101ce18441708dbf0d521acc35586130cda185408b858d0f362d4422687210f1e086c5fb8b2117e51e6e3108069015207240f58bed12e631fa310c5e10b4a120c2b286210726178439a879b090207ac5f690bf18f61e245e781311bb231723c4c5e1072607ac27a8735181d1dfe5a8858d0efd1dbe02a83c28edb00cc02481c700d90f0e0ee90e2868b0cdc0738bad085d09562c6829483d707ac13380f904aa0f0c05480db217e039c034834518720d943ce8c1f178e1de402486710c4e1acc3758c308787099c07c825501b642fc2f085a509060d142b2862117d216940c2842d08622f1c0988c2b01aa031410ac87310de0f0c43b41eb84aa07ac27a80db180e17842d284830aca188410a8be48c43078421f421589ea27cc608835f178a303410a81d11b7d07ae1c987a303d6310c0b28bad18721e841b18be9186211f401d80910f3e18846194091802202420f5c393175a0954134876d07da07ac3b74621a18a04120f5c393193612041af81651e3e331c31086a90d6631cc367866d042a04140f587888f4700141c982550ede00145f447a19e3e30ea3cfc4310866126c17f479d87222c848469068842f085c0e883948f3731d41338c108f33010c0874797851e043c00881be8f2b120c2d289f48f271274267478196f61e044c94791885a10c4365477f8efe12f23c7ccbd164232923c6cbd917922c845eb4787989e2f5c0e38c5488cb10b42188465112510be217843101b643dc3af8c188f0710b421887868a4f1494293878318711e1e2d483e68f07442c6164781878a2db23bfc1cd039230aa3bcc1a710b2073c5e3477797f630ec10a8c6a8eeb31e41c88c768edf300c1348bec8edb32fc1348c788ecf047c2304761832216ba3afccbf04da30e206dc0db1846301c1348c0e81b7036c641826718851d76024804b12451d6e2388475188510ee1e4843a844b143421982248e8b2254136887a8e8725844d6473f883619d239ec0dd06d20d0a2c1c583024a0eca39ac4830b4a2d42223c59105b61abc35587130c2a111a399c09320591c966a58d6704d235c2066c19301991bfe67987831a210d261a483b28df736ec6d682691b1d1bde2dd89e88dbb253c499895307822ada36dc05f188d) (q (ReplayFast.packedGroup 6 0x13c38988a1051a081c162804f0e261cc44504735a24e03f47b44731809e078c18082a70552142a079c249047a03ca389c04f0e26013c89e832f009e0a4c8a14713851a44f2385c0fd13cd19ce7a6893c8baf121c0dc450b830e09d2123d09304c101de8c6845704e9013e027871300ee081c0fd807c80f3224c122807883f73f54803813f0a160a3c4d240ff80b206fa03bc04f0e26081c07f828f027e07ec03b80b1085e08da03bc207027e148c1a380770026010c10c8247056a0b0c10187551ac210c62a6845a848f091c10380fd0ce5091e3858245048e21d207fc713009e081c07f82b500fa40bc058820320a6115c7c341fb8036175a07fc207009e1c4c0cf807d042240bc058873108620404644823700a203840fd850b023604ac30b8309065e03fa184c309173903fe49a89c914a203fc5254731809e0a52393ca5314ae29544e48cd714a11c8630d80b9085d1c4e79b804f1f660c9a385c85f049224f2145c22905151c1e1dd87528dd7061c0df46db850e039a2c1cf390b05013e7d9804e8dab170c23545d78022175a364cb7b0d771aec5c045858daa161423546bb9cf2264a2f2ceb304ce374a24fc785093e179472346b788be080a33bc3e910fe360a31ec35f21aa0cec0434179832605e42f58c6c8c3f0a745bc460193260eae4bd829d12e10ea644288f710d215dc47a427985261b6a10ac0ef1efd06ce1cb82fa80f3240c10a404f8d6e081c149813f0362013c0ed861b00f2010c10c833503660b0c2098540836706cc07e8a0304922212027c2930d6e013c6c3807f1b0618f42c8845b036604c46658218836721a4124898e809f0a4c14686b70db61adc30f835f03c60c04114807f1b0e0eec0d981a70526081c09f828d0386237c231863d0cee013c2b9827907ce1b2434887270822445c3004279851a09e4009802303f202340848527058a03841d483ab02b20e9e2ee80e684f30f5c1dd828d06d61aec1d583a701ca03841538bb702b2150c13c46db856a0b0c31e86770c020a7459a824911b51b2682389628d770eac07082a70d320b122a0c5670a82116a30fc61f02260862027c04b0dd6429c3558249009d14260cf850b0a12157c08a46b7840e3cdc1468293027e324c0d989a488c7118c71846a79a123b4a13cc6b70b2e1c9c353869112e209e44bd46b78c1618345bb46a78e5a1c9c37a8691221a411c58c4219928a34f410c8d9a8d4b167c0734677928e2c6a338c023025518f647a824916f9188e1d583e68a83188c2a088ff04922e7a2a0c5410492026a311c5510a9e245c1248bb48c430a9c070461f8aa60924308ca0b1ac6261a249c5a301cd017e02f84928277129409d45d7803a175a000c1310d4e188c000460380ae29fc4e2460191ee09245bf45ff825603822d9c48d08e63e422c7c1870381158e074802a8a6f11e44ab84f088ab14dc22a45538aa6040c083885c8aa721b407e88888a97117c12f453f9c2a3bdc756453982a6038229bc26d174914c60288078807300e486b452f949a29441e289348a570a8c24f452783d209821fec3fd03010ac6158820489eb16f40a94025804a039a25ece0f1b6a099c742449f8f0a09b41338ebe892b07443524493875e3f1a248c22901c10fe621181d103a634ea1d6c2a10e9100161d683f707f2039c0028f84890f017402c80e081eb03d429f90c888ff149439e446588e23c2a0d1c1a31c2110ce148908488630a3c8178a63030910be143828506d610b604680e08847385475581d51a390fd61158758877b158c1de852f0a62148407343bd91ae158a002c0050db50e5e002849e8723001442d433b800a0cea1b5c0051ab905a6002816882cf00140b341af800a06ba1b2c005168d0d160028af4868300144e3433f800a28d2181c0050a6d0ba600289f885ab00143a64275800a2a0212ac005183907ae0028c7083d3001429c40ef800a03ba0d2c0050a9501460028050832b00147d84187800a3e0a0c2c0050e6104ce0028f548233001479e4109800a3bca072c00501c9039e002860281c300140c340db81b6038452d83c514b103861e588fa81b724dc49c83bd1275035e00286db05f502a622c8451099d01a6333804f8c2a42aa023c451099900f645783bd07962622005c27504a900160028f5b000a00f4217800b1886301c1b580470b1a16a4054875b18621c2c293842d086600fc66486b30d5e1aac31787130c2a154c25b8511066a02ec5f48c3f0efa30da023c6c90009002e002800b04da1e0c27a400b800a1e0c01e80a90016074c639400b807a036c0548c23068a3e5c66486ab0c2a1c2c00290f51ee9001601e804f00d2001400580d7008e03846218c33178e2e3c603803102622c3c054870b0eb6073c2c8870681c3002c00280e1161e00f407340d78016001401e80d701c21e7c073cc1304da329a070c069007a10b421885ff0b561b2a06bc43108660be4619400b800a03e40b280910016039c619400b809e01a400283ed06be0594048803d00162f845e8811908fe010416a400b800a059404881eb00161e7c63b8c8507862fcc62581c70e123292005c04f00d2001401e842d086217fc05485ab03aa248c7f78892800b013c1a2803d03d60e5c0058c79085e1d7c5eb816507da024419e803306be32345fb8013209a001435486b3078619bc3368c4f0f0e) (ReplayFast.packedGroup 6 0xbac4c3403f81fa04e201bc037007e00ec69f47d3881e0d2a3e8c11708ea43723e7c2b90ebd176e2ed87ae8f9b382c74182691d39193e074864e8f971ddc13147c989ca138c35247c78eee0c4a3e2c1c91b3e099c72846fb88aa1bea3e0c06f07dd1ef67bf80868f77039c39883fb1ec11ee622b844f099d19f619786ca87830f0433e89b687830f045d347b781ce324c16947b588a21b7a3d9c32f07dd1ec602b8f848f5f17e42d545198ae6047428c404788b2011a3d6cd9f1ca60da472b47ab9c0e38341b48d8e8f4f013c53a8f1514411e963d387a48f531ea4120824b11911ea648a823f16191e9e3d382410496231a3d3cb0b047e244a3d2ca3b14d51e8e2b68236806f35a401b8dae80ab015483280b10e6d1e866a28ac28f3f0cc403e453789b614da1d1c35f07451d5e6db8e1104ce3a1a29fc04f12ba1d5c5178931145640d4513445b88b614fa3b3c3c50ecd16c62a885b080ef08a403b468d809e319a31dc44f0c750cce22f833289df067c277424d809e0932129c04f04a5093e027824e8a7b14f434646d18c161b4221dc60d0875099629e826487ff04941ff465b8312196a3cdc18915a515d61648b82848b09142ba40c9809e03223c8c5891361022602780888f1f381c748821b1ad11e360278d8f1b72086c69f47899cba3a5c5908e9e8f0f36bc70382671d011e166da8e0f04da3a9a3c1ce931c0e09b46d7467b9d4a3a34738867b1ad51dfe0a190168efb14840c0416b82d634d23bcc21d0eee0812273d02f040902ae33f80ab03ca139a3bbc2a104391dd618183b48e2f0eec38b476da1ae4004791475f815a08123aec75d14090d4e12e835304bd12a62548a008c3f2c245688b07053a2b7a26ac61f16f512a65bd898d1632260c59943b989aa0ed203ac0750952135407783b8803319342918501003204523aec9f7140e0a744f8475ba03a2e023aac08d040913e627c821c8e9b10d41a4433b81de0cea3a1c2d3043916162c280e68b7316e4099445581f21152287c50f04b91c864a48aa51506313455047018a0e2392346c2a504bd195e24381bc8c470c4446745ff83ae074c67d425b9536096c55045c58c1a153c8da843a8b7b0ba483a45418b7a039a1f7c94907de2a82294c949154e2a843df89d488c71a345524431830e06ea1d4c743175d025601d809508a50e8e1ac808684cb0abc078826486f719c4070435d939224d452b87bf14a10d2649a8a57147e2944525811d0e5d0c9e02885fe860304943ad42dd9c0e3a4c1348e8084a31c8c689423d8902071c51c423b89ca07fa11ccb4b175d0866365870714fe2eba09fc35d0719027651881fe80ff11cc2378e9080f3047483d904680db060c2798236809f01b4027809d064d013e03c807f00da013c1038507097e0c041478a3114c604ca03cc06d009e134c03c8301040e04fc03f806d009e0cb41f382950e4204a42c48a15089501e6036804f09a6360c1808207027e01fc036804f065a01e414a8721142a26b203cc09d00f107f61d488f083bf342c1f3407f80da027411c406d852601fc036809d082a103c2a0407f80fe01b404e804f03ba03ce30d833480ff0a4c103809d00da0c0403f82c3056e059c0fe818300260424079821880ff02741bd8207027e013c11e8565086101b602781e1065a077c10f8207009e132426085110386077427b861b02021be40c1805b00fe19dc1af8463006a0b7435986270d0e0944062888f00da0d24380823a869319dc6c186cb026214a41d9834915320862124c98b0c1a3f2211dc3e907ce060c0cf804507be29941248353218e45420efc04f03c2013c26481df0cae105c10383010e2604fc15a80e70c46059a0efc32d009e132432b83e70776081c180871300fe04fc04e81df01ce188c2c483a302ce0adc2e286c90752182411d80c515d63f444f24657809e13246c1832d013a1d340ef83cf0cad077e04e81de8e9b0274434823b12bd077e478823b15d902763a681df0eba013c3aa80b1040e0cc404e8ba9046d1d56027820706021d3419881df0e261d523aecf370e9a013c10380d50b4202b4180820906d51d3619881df0e991d6e1a683b28eab0274099475383d63d0a3a6c4d3009d1cfe52485b514d11cd620d81128e1704cc51b409d813a1b7a0efc04f05260cc40ef46d58c16166a368c60d0c0a2ec20efcb2b009e081c149813f03be07848bc820e83bf3cdc0ef8c928cbb197438589868cbb040c083891c8c4311f424088831c990d0624185dd0681159624182e90ac9126e1c68087130d0d3e174830986060e3213cc49b14dd046608c86d48493197407b404f84920d3c027807c834b18840b3404f869e09240278207042240bc00f8301040207f422b82a71fbe0c241988673056a069413c45818b0216aa1a7c6d10e6a092402782070a461cfc1a746578cae2bc239fcf1b04111cf615583fb16451cd619886d185261cd40278d7d0da11cd6197828d009e450a398c0d301c11c4e27287128da3013c892469f81da149a13cc21901fa1b4434f42498492013c13c8293047109e61038279027e148a338c01b0ce11c4e15481fe8c3f2ccc30f8b1884930cc413c423da272092411e88c884f3013c38988a1051a013c38988a104f2013c38988a1051a013c389873111420adc39e40f381e61cd239ec04f040e078c84183008e63))) (q (q (ReplayFast.packedGroup 6 0x36e078826281a3098479c8d4c812f0a0415180e080f701ec715408386c635d203dce2506c6388a02bc50d113901560b180e080a714bc1ae4021889a3ed200fc08300fa0cbc3cf801f1c06008400f83e90b4e008400f83e9051e084402b879f00a641943d382c105660974080834880a701f4010801f07d20a3c108902f21aa0f8406980570666079402982c1057e0acc12e8055177a29841a4810103a63e1c250890b074a0c4a02ac11516c9014e044836a803f015400f85a5012e007c02a858d004201f402b81ed0f3e034446f805301f624a403d80db05820acc10e8b6b09cd036e0278a25020619ca03dc0bb009e087c649824d01121a0c15f86670c2243e489740538042015400f809701a2163402b879f01de014c08d80db022e0afc5ce8cbb007604d2029c021003e015c0f6805501de046c1608b6b056601bc029899b00f5046e027825a81df008400f809700aa01f4068858d00ae013c3cf833301de079436e80db05820afc1598b9d197600ec09a811a81a3069c7c384a10dce0342077c79f00fa015400f8097066607940cf858d0042034c02b81ed15ee01bc29980ef00a6034464987a30112156c15f82b303de00ac016811b026a1d3419d4135997633540d9836f0559046e61e8115822a2d7a068cf87030a11341b2401f8f3e025c06880a90422098424f807d0f3e0344054802101a6007c10a808705d6126a00fc0d10042015c027825b0582015415982bf0f3e168404b80a9205e007c0ae87b90b1a07b41c7868f005a1b640108c3d0422098400f807d01a6015c0f683330f4607942368a6102b20b7c35486af0c261b8c79a811b0aa20dbc6d2411b87a204564fd85f31659034604b8055004201f406980570f3e1ebc08a85ab030a15ec2bf8c93042a021c08b849f0d3e0344398411781b60d14120898715f60f1457c4101977a074c0e68dee812f0a3c02ac295004201f404b856700ae07b44d6879f09a6018c02a82c10a7e17740c38fde812f015c3cf84d303da018c04b82c10781025e3cf802109a6015c0f689ad0cea127c13f8359074624a424d8a5f14b629644dd876080ab015c0f689ad0f3e134c06980630582022429f842f03f5008603e832f004201f406980570f3e025c2d183d9205e08441478327121a045c02a810102361e9a080c10102370afc2028538822f0b0c15b8698812f008403e805703da1e7c1478325205e084433d809709561ee40ae85a5027e0e3c187806f083a106c08d81170db21e9a08bc01f00fa0084147858d06be034c05d805703da018c10f87a3192611b404482b30952127c530815905b61aa435986af0c261a1c3718f35049e0f4c3078191087a1bc43218679026a045c0ec824c822f099c1368e62812f01f4010828f00ae0844817801f01a607b40a88327121a045c2cf841d080a025c0a980890556039a02ac0551f0e128415387ba822f045408b415180ae07b43d589dc827f169409f887d0f6a04ca010c15100fa38cc0a8829500ae07b41eb802087bb324c3d3415180ae07b43cf84d300fa018c0a88211065e150c14a89ad0e0e0f043e3876916d2263c5bb876116f90f0638389ad009e14fc13f87e906b7288455284b51545054614a805703da26b403e838d02a219f424f415185021d2487b81510e6103ee6e78d411bae378c07d8d96868b0f0431240fb81f6074c84b433b94b6290c4e68a490b6229a2156c51707b906ce46f804f14ba184466a8cbb05be1aac35686150e1a13c422284b707b9025e2ae85570b3e08743e482b30abe1b641a285090b96025c1fd8490800f11d40034117869e21f202bd02f00ae020e1088799008601ec028c16100a1015e041833b0b4e01f4108832506760ab401b80830b1a169446f828f110e0d6c08b80571f0a3c9c0d982e906cb17742b5431386261cc219dc07d01060c9414782110f3e1bec130825d0a4e09ec32482a106c90cce02a900686270ff419d42ad86260e1403e83250626084404183d901a61e7c37d833304c2097422c85c31f0e0c9c15690070c92124a199c28f01050c4e03e8313065e084404180d3051e0c9c486835f083a10140a98539052e0a9c1f74313810615fc03e8325065e0c4c2ae80d30f56015c7c28a7f0c063ee422b8543083a101436c87b7041e27545508a9f20b62a9a189c08304221bec199828f04c1020e1fb807d21ce00dc1fb879f09a601f405d82110bb6159c2e688df065e21fc6b58ea5097a020c18982a11ce1176e1fb807d065e21fc3c243f7852a0fdc1c2879f09a601f419783250bb61c1c3f045db87ee44ac878452b910e03c607880ed01c114a61368e0e87ef0a541fb807d01a60cbc1f3812901c21bec10883bb083a106c20281530eee1f8c29443f780fa034c1c680ef0df61d2419987770fc621f4197812908c603842958e0e822f1e1c3ab84bd05be1aa435586130d9e185408b83f71e2641b42478e5487ef1f147048ded020a3cd4299838f1efd0d6e7c38185089a11642ed856a822f1e1c1b78361022e36c46c78db320da1f141ad83f703091eae1bf8af6822f11642998f870f5a045c3d547e19ad63a347528db51c1e099c3f087088a730acc29c41059c1238340828e048fc70a8410747e1925209fc74247df86de0d846d947db8aa6092c30847d7930e03f44fd467b8a4e0974159808887df19ec10783ee8fab) (ReplayFast.packedGroup 6 0x8040fbc20f1441079622f8e7306be010c1c5838700f502ae035804300060a3c2e181651e6e004c160821d0db20acc0fb85a1015501ae001816500863f14850877b01aa3cdc009833100d60b0410e86d90c420a541598b3d068a02ae468832f086501ae001833109a601ac0b28113083609d2035c00302ca010c06a809f1f8a42843bd8f370026004419880bb231a059c86f8b3d11a2237c035804f0ac61f8c089829506be42dc17f85b080d7139419880431e6e004c10481e5005a03e405d8a2f126228b450d8a230c1613f41978a2b079e443476084610dda047433f86c50156088c035831684eb05940018113081e010c107811308c60e1c198816b0bb1000e0218fc51e6e00441988293051a000c351802115ba09d2351c2931e6e0cc42ee858f0682078a1a4c28f06911a1666d83890d091a7e12e825f00461ada34cc38120cd07de27181f70f6d1a3e0b28b268d073c1c065439387261a0c3c589290ec90e4e27787650c461e541c985848d0705ac3b2467d81ce0a0c1c8467b8066235233cc8f50126281233ace871a22075470242198646086231ecd4b19a607546b645f397660d6c68c4083934e020c6bd450da1420354058816687c31a8c5024345850e17ca12ac61b0a1a1b6a0acc293000501ee2ff85850c7a013c1f0400386520cc45958b8d064a0cbc0ac80f9038602ec33c8f371f8a428433a815501aa107412a918d07d221fc7bd820f0bfe103420f8a990766000c557894d155a0d143b3400380f6000c296467582b20ca41988b2b0cf23cdc5938201041e19d233cc3311656087479b8679164e1b6233cc7cf01a90ca614683290cf2193632681e28cf3083c1948675865e0a343904673881e044a32bc04f154516c62d886fe8c9b01dc06a46478e82384a0acc28d0526191c0ac83311e6e03541978b2b231a192610787208c8f0564198821d0526035479b82b316561d7a123c44d08a2091a31ece251bea28e467d463b8e260d4407346298bfa18f20acc1e313020a340f180bb0652333c79b80d500ee083c28581590df50ca614681e31f8a3cdc06a84870c42163a0accb55177a05643238329112d189622083708bd72a9c541829d15190e5e027872086770a84078407b872e0cec03d45878bd61652238c4850b01020e6818082872f11c403d42fd872e0bf217fcbaf0b0e0bfa310c0ad0e850ac60278a9a83033e6c36a408d811a060427282b08bb7272450284b51405137626e85da8927124c52546038e8a3b0c72682671bd517fe3108ed88b6f16dc36f45f391f2039a2edc4770e1d17663938a2087730ee452845cb96fa280c4878b7682d723042ff816a8b8b35cc69d45c39f8a3cdc2eb454b8eee152c3bc43b996f212d45bb421183120842128c2510e4633dc0e28d06869b008c1a683b88b0726b42c1453b99c614ec68e45b1911a429a2c2cea71d0a09a470742339f8603fc11945498a922ac225ecd371a4209a467d42eb85d612f42c245978b4a3eda1bdc2050eaa022c1bd458b83a6075c66f4563809e1e3a156c04f05590d1621a83448ac30e2c8cd407782fe01da22ec45d0c99157e0cf863a8aaf138c2ab455d806600bc01a8d4e834306842b142ef85261e5a168c2d105dd0ef624183bc8ab30f1c2ec410b87921712015c10d021600aa238c36d11c5111e238836d088d0ebe1d780e0832b162c0ca4557845a4632078c0f104b914fe34a8b948a7709b46794529940227f41e2892086c73c0c38283628a1714f413d850a8a1f3c5c36544f584d23a1a277c1e1003d0df61be88c289cf005468744bd8a760ec225bc283054a039a1fece8f1b7e38420f7c1ef07f9129615f842089432404708449b9ba2099c75844998a5236d2249cb61096a2d8a1dbc1dd0f25090e3d48a3d14da090c45242f99f760eda05bc9c1016e02e417c43b7876e29fc22686d28923385472f81c71a3911b64808782887b16a41f443f987f2392c86d8d00845f42541c8822f0a1d10ce52b862914a109d6146827503c50766364875d09aa07642bb875a86330c6437d442d883a2d8a1fec3df04610fde306859687df154452b43e19b7e1f9a1ecc43303c50f067468dbf1c1d0ede7dd8a7f09de26e411843a39a9636fc6b4436786963a9a1b2c3f91a02075c72542af85020a0c157818101c1040652b88f713262d640808b7e86c725840dc88e500b20c7a1a2c6d10c12183c5da40cf831e033a19dce3b06ce391a199c16101c10c9e14783e8855f038415780da8627261c525806711d509960dd85d704ca061a187c25f0c920e42175c5f90bfa161216cc1bb030e16fc0dd81b90bae061c00d801d09e90ab60c98732834f069c51042a3818a276a13cc01d20d5096e304832a849f022c216424da31a069210bc4db042d084e0278212842b34a40628d7683f707ec17142139b72369c1098d3e8423062c43941fb9e3a0b620f6c3cf16e5076649086c918c625ea0e6c5590ac211aa0d9c27908d612643ba40e3935a038a01ec03d0fa9069e44c80931391061652984ed14ad058e5258935079a29520aec1870cad056e078826080bf017c18f4153893a2e220a8c38d080a43da09fc0e7072e162a09ac77307a5046e68d8cf30436334a08bc98f096a264208ac98f09da264a080c067031e056a071c0e3076d03ee78180e300dd03be80c8f171e060ec41d984a501c5)) (q (ReplayFast.packedGroup 6 0x102c2f7817302da17a42128d4716f507be53f90c682c3109c2128a01080627fa0a7c14f05622ffc5f78bf5060a1ad43548f1917c60bb40a782b106da3d6c5fc414f85620bcc23b814f02c200ec54582c31952053c0b082b105e611dc16181ef182a0e04215842516be0c845a741ef85620bcc0a7816108ee09b41618c3482c3321c0a782b105e611dc2158429084a434c35f86190dc62a4464581ef191e30bc10d81610d8107be2158429084a0de42208b8517260c8c19283a111fa1c142ec8c5e82c315341e8414f829e0bcc1588161190e10ac617847704362aa20b0c47706da2b320a7c2b105e611dc1f2814f0856321c360804f18bd053e1f282b105e611dc215803b15160dcc0a781610705053e220814f03de107c2158427084a0c942058ca9120e283c04986c083df11042128b7a82c30f94220814f06be41f41d083a503de13f402181610ef614c20f7c2f3056211dc2158307009e1b045ea8c9d03de30d2183c42b18ca0c1c614414f8856109c212814f17210f962a882b08707301460a830784361b02179cc95056211f45648cb285db43045f342c3860e1af466042b185623332151c04f05450ac66208c01193211ec5648cb483df013c020842b085207440258eef17b60bb20b4c47b0a5901d607e8a4705e62902039cae7016201d403980b10526007c06a409b890e1baa03ac16900860352039cf370162067c4c382c30566007c14680f100e613bc04d82b10ace0cc41c182bf192607bc4e286110bfa01d422a83e50ed61da2161c09b0562159c79b832f10fe0fa41c18c9301123a9c6c1904085630b0416191a3082a19da04dc09b0b2e0ac420a887f0bf30fa46da45978ace0d2e1a5863a862b0cc42fc409b86620b042b3863b062a026c5cf43158b2e0cbc18a45f989de0564269459781620cbc06a83e909de386c6da451f88f63f6477744fb86262d52275c24f14c513a613f853c891b23ac54d809313f50e6652a8a57077224d41cc85770bb50e661dc82b5148a0e64229c2bf14410e6652b8935032222440c283988843083c8d180699b1e36c46db8ce308ea01a21f5c9c914aa22645298a4d126a452c0c589088737093c10241198bf20462178c57305ca3c3436a42e583121a0214cc33504e3103c8d5426f8ea617742cb415781fa095c0ab8b9483df004c0f7415784ae050c34b86930caa1a2c34e815704e209bc315829884b300fc062891a83df008c0f7409589ee02d41724085833e141c2dc404d8da602540aa8d1b009a10846898cd31a2a0fac229808509b6234a026cd1b012a1b4c5b2881b10322f345e5832f065a0c844758b61169e062c78784ed0c0e13a427584fb014a18c431c8a9b0d361b1438d892f0a3e12341598b2d0286415c831861d04b20e6c026865f0d720bc2369c41516be334c68d80950b9a102c6898d1516ba00ec26d814503f6261c30785de8cf3044c671409593f6105c68d89fb16be107c689874719a634545b282db010a1aa404a86b50326434c7e78ff68ce3456c67641a586a208dc0d245e7838619c412585e68ba7070c00f88d0834f41bc84e83c72195059e1ad85db0126069c0b386788b0f161c2e946d18b4a1d4223ac47b08ea3aa2366c987020e24621fbc57307ed1b1e00685228bc7261c033856888cb14842b241cf839e1192239c0c50ed90c3e4258884847711cc67a4167896a23ca02fc1670476145402f80e681db0cc412e827b061e03b43bd45878bc6161a35bc01f19c51ab66a68f1704c10d3600a834c80bf17f402f42918522007a108c18d042114e615f85388b033344093857f15ee39f47bd89d7168a160227cc2b309f107fe0ff820300da093a31eccd90c7a07446ab46a38c0e28847e989b514a2100c527467f8c16181c5c044a3876a0ecc25182fa83432c9c0d0467b86be1ef2338c8f315de08fc529465991a2078c510463b9b7618ec32c8d9c8c7736746dd81d103a618ea32cc04f0cb114b6025852c8cb324046ea406983aa012c019867b1dde21ac4e78069031e19943058ef5150d18ee67784ef1bd118860e1801e88330e3c8344389871202640898419216517ae2f58aa48bb326545cd43598b060d622d8c08b05c90ebe1d780e6839307243e8456981fa460a1e5c3cb0ec5155e338824e8a5b013c0e8886a89fb010c784444d8a22134a034c47503aa01a460b438383b6007a1a9c749218e0d4a111c487142507a60f48222862f013c51042ffa21a0f3c8da42e594c6155c073405f8306017a041c0830a590abe0c580931f4509d6001810884470abc0ad420988a211345cc41e58c3628520bbce050ad2394209bc17502de05dc096412380ce007c68b40ab8c1a1824563407b879e06441c1813680d70fb40b28003081e3d6c34c80f900d60a3c78b8893066224d45298a510e9e2722035c3ed081e000c0b2810f07da0a541ff801f0b860cf41af8ccb1eb602ec297807a8007010c79b801121423f143bd8165000601ac14781130b8602ac0f288d10b521684311863b041e3dec09187b283cb02ac0b2806b02260a3c001804301aa027c7e290a10ef63cdc00880f903ca0b94678863b041e24c450d8a2313862874165842b12fe062408e86c70d9a19643218145028604dc5148a1f07763cec814889c83cb01ac0b281130086428409180ab00060a3c2e18f37065e004c05d852f03ca) (ReplayFast.packedGroup 6 0x70c1478323011a02561b1861a811b179c192803c810b013c2a4406f8376174a01ec1c301c6117401e85d31f660a3c0dd403d81c6130c0cf845d03860a3c2d0803d0e023de450984f301fe04cc0a98025146200742e084e50a72016a01ec5a50b420a3c07184c30662067c22e81c3003e013c01e8089176604cc01285c1072201045aa8ae901f201bc45488a7115606a412b8d0480df013c11f80c7017e29cc4a18a7114f20b1c08e8147060d010604a86f8807b16942d4828f01c6130c0cf845d0386007c15f80410566141c0428a15065a157c099806d0ade1704311806f060614a4254803d0f021f0c1c6860901f20caa020c0e30b4216a414784c3033e1174290821d0266009404684e506f6035c020856e81c7070c07182bf03961ee407d8113164e1b640e182e3202903ee0e585a5038602a4701828f003e096c0e28f790f26127450980fb0412007433d82e310fa13ea171c01f1e6d07160de8cdf038a338212dc1cb0b4a070c0548e03051e038c15f801f04b618441718b55093e04c44c742e38c9e098212dc1c301c60afc00f824b0482096c79b895f01fa279212dc0e3057e40542a941cb81c60afc0e1801f0396096c80a87db0507162c338425b8ba60a3c0e1801f0b85085e08189588397174c14780e3057e070c048811303724054058827481c70a3c0e18089003e038c46881330b4a14f41ee801f009e2ecc14c8b5481c70a3c0e1801f042e0cd420780e30afa15ec09d859f0b4203fc0ad90990631038e0e18217066a103c0278bb314fe0a3c04480e70a7a0a6404480e7082a007c0278b550b4e2d1454d80e306aa072a10bc01f051e170a064c6410c8a16ec31b80c8842b181c10a87290b0e165439d85f10e05085630387150e72146a101ca5314ae226435189c881d303a487041f5949a019c47641cb83963e04693836f1a65072e6738ceb06c233a20bec1a3176505a625a810d803e346206ec00d03c5036619884ef01b205643dc84971ec9036619886d0818b1a0c634409d95ee14cc5df40878ad21b3203ac0751395016e04e820280731b2c38380d90e2d00360438039001a132419686cb10fe016c062830108d1031600684c102ca0c8c04882fa80b700440be832d010e1324006887f021a0f8402d804f08c603e438382b3058210143e184d504b61b22043c1e10646003426080390386021c15f809102d1021e14684c9010e013c1968720810f0cb402d800d898a13040cf84c90396003401c8087069e11ac26b835f065a013c28881c303c2107420d8217199e1b2c23180dd09ca07d414180e70bfe350c2c480c5042a36fc5a042158386085c02783e107ca42e436484a920961d6a043c4c903960cb400684c5098200e40cf81c3010e171c073808710fe16f4191833108160854314801d09ce05a617d8168810f21fc027819f0a220ef410a85ff010e0c0c23584d70d4e13c4388866d05c60b9c6cb83731c8d0b8e6bb89731c49085628884ef042d072e26481cb04a613240e58039081e13040cf85210646037414186cb0df608541d68f16850705b420d8d6084a70cb443f41cb807236d47528e8d1c1e360c24080390a22070c87c8dbf0cd20d7c1b8870d0886072a10bc04f09fe36fc7638ed3042e34a210ac58313a6149a02dc4c900b61b2c01c8d83072506be2f08b5080b700e40e1851100b63a947078d83035e0e540f08d16835f136c74d405b899206bc02d417d86463dea02dc215098200e40be83b506460bec00e801100b63bc4087417d82fa0c8c06b4215807208542648331033e1444129812710fe2e1c1af868f00560f842c1838b083617fc16e87250f9a1bfc37481fd07021aa404986130a6e1e22129c03909920ecc0d7c38110fd0376107821d08c503160738283035d010622f82ea8073078426481c30a220d0c1af838706f20e141298041088217fc66785631dde199433586690d9e18b438680dd05c610947488d791d92031401c44259e4609b476542e39ba63c8c6e5404184a60d0c1c3835f038601043c68dbe8083094c1a1838506be070c02085ff20160b9c136845a84a711041a1838506f20e1c1af84c904a600dc7038e131b1e385470682e30d521b3c798847e84a7013c1a183850bfe0e1c1af81e10386144466783e505c21acc317868704a6356471c90d919fd094e667804f21da33e46a980c504a50f960278cf71c5238842398d4e81bb339c69380dd1a590d0e22084c907d1037606e85251e620d0a028c043170e014408741af8eee06ba10ac4c9098a27d208dc04f023505a66c1876502d2355467d8e251c8a38b4062886282d324046948ed3042a05a476241cb8992159a096c24b0326183403383cf11023bb476085f502ea05bc09641bd83a2072c6c54035806a381c74880330a3d00d601a89010c8d061e0c381bc87a32404709414f9d12384c1338db880eb053c03a43a5829e1c721d0c14f0cb50e0e0a78574860f053c8134305829e418a060c14f01810bce0a786fc85db053c325417b829e05ea161c14f0c390ac65d986fe84370c4c02641c787761f042314173989a21820b6c48305d211aa0b0c033038e3bba0a7c1610806053c0b0842b084e0c842e4414f829e058421584270642105c504414f82c2053c2f7842b084e05cc0b685e90bc20c846a38b8a82c3109c2128b6f158a0584202842516be)))) (q (q (q (ReplayFast.packedGroup 6 0x288205dc06b065e03ec06c8063003e070c14680ff154229dc05d841f056e27540c6894915062a940ab8a8c81ff2a844a48a830a322a9207dc331171a0c541a08fc081b301ac197846301b20ca451040d98662070c468816b00560d6c14a8e1104fe19d43ab82690712108a069cfe9208101ae069801f041e013c10390a11f8a3cdc28684eb06a2093415082b702ba1c2c2e9806b01b21f2437d40d99ac21bea069c207041e0364069828d0956193207bc26719c5034e149828d041e034c19d80f7041e0a3419d804f0df6059413a40f7865e42fc6c1887f07160cbc43f804f0f1a053c20e83e101fa0cc420d811481b303642778d8681b30a4c0ac8d87066203641a0856481c7120c04440db80c20f0a06bc41507d1031e10b87d6817f384c1348e88815f034c08440ab88ae113c044409b83d6022204bc09701b50226268800d099501762d4803d81120d7c7d984c3097e0034283819f00da16e42d085a502660094196828f003e0174119839109ca15bc0d9809b060602dc0488a130c3602ac01e8432815702ac0578623092209a405acded1c1a1e7470440af8a5e1612055ce8502ee14ba04dcfb3033e141c2d28089061215ba044c5071f66067c09984bf001a0a3c11984e50b42009402d85b90986170419684a480bb148400682bf051e00ac02e81330a7a02fa042c3b50762049c7bd4005935a3c5c002888b0752089411c40738ace26ec02fc1130c7500ae015808d062d00ae0278a2100e6013c015824b10c200ac2888073068e017c027824b116a12d4305808903220f3c0b988a9010a22ec20f89d501fa082c458858901ce15042df88b30dca22aa042c07300be013c015824b116a14441a384b5015d01ce015851101121e9c0428c9280bf017c039802b062e092c2888089009e134c2e98861010b3f54058842f052901ce7a6802a80bf103c02f802b062e144403983470a9e0212039c01f00560c5c12080730206026c1f6828281371134015405f80be00ac18b851109a6007c1b2405f81120a5418b802b0a2209bc2e98287074e010620785668057013c510804f00562a8c04682950112148c196808d01120adc2b282b5066212dc00f804f1766118c5aa8f1f097900ae027819f00be275432b832d013602240468295083e148c232801f0662013c01588b9152a2afc563823f00ce3204055880114fa2acc55c806d1a1a039c02084eb04fe08d42ea8b548057022420f852309560cc4027802b117622d4057c54d05fd00ae044808d052a107c29184650956007c027823f00ce00ac1f3895d062209fc25e402b852a007c20f8089009e343409480e70b5a13ac015860d079e0bfc760910d1dda153413586ed02de1d2c54b402b883e02240278ac114f618140d88041046a04f413f80b5155e00ac5aa405f809e017c4a4409b809e252202fc0af0646013c0cf805f015e026c06380d701c6194c45a40e380ce023404d80c7003e0a543468a3701ee0fa420d80e281ef0224188849d04fe05b425e40e382aa0b1206bc211018e0234044804f11722a5455f8aab00ce02940a182c70166047408f8a89157216243df803f158e19042a085bb09762aea063c32d009e023423140af809e2554027805f116e023403380ae81670b0c4cf40af868e026c0278abd0f42183407e8ec08137055420a82c480bf013c198805f065e2af202fc04f06622a4c4aa808d15860f3c30687bf0796411202ec4c3097e04cc119811909ca016a02ac0550386007c46885a90136168402f80a900ba16c4311808d0b4a1244128836d065e03dc1078f391ce60e3454d409b8386007c02a88d10b42017c02e85b10b5202342d280c7026614f40e1801f11a2188c04d8183016602bc7bd820f038d031e0e1801f11a20c7406c833480bf01540e1801f11a2017c29e85210265017602a81c3003e234402e805f0a4207a202fc05500bd02fe19885a5003e04cc389820f0561017e0e1801f11a214840e1801f11a202342d284910b42010419881330e2603da02ec0550386007c46885a90c4602342d28491018e09441b680d701c6017405480d9017d017619d80d9066a186c02e805e81c7007c197821b202a186c07140f7803e083c5d980fa81af015411b81c3003e2344099871303d202342d281c3003e035404d40c78b1a023402a81c3003e23442d485a50022005401680c7086a035c311849104a223741b680f702661cf4070812b071e2a7207dcd1104d233ca07bc23101c70c842db40d78386007c3118491034a04ac1c7825111ba0db454e40c78386007c06a801300aa070c00f88d10b4a023419a87b90152186c10080bf82b6026e10781c3003e0ac202ec2b502121bea02ac1c3011a015415a80bf013605fc063805d0df5026e0e180bf00aa0ad4111809b01ae332c02e40d7811a1bec78f87ae817f14f413d809a80bb070c02a82b7017e3c0c00f805d0136121c2fd82a9037e08d45a282a503060dfc07b804507bd01762d3859f0b4a150c15a81c3003e023415582a701ce142421040558386023411780d701c61bec0e1841f00aa05fc07f80fb013501560a5805d00a9052e20f86eb037e03ee7b084091689038e0e1808d02ca035e117819d058a0b6406b86fb0122044c509813b070e2bfa06bc59f074e15542ad856c818f024459386eb14c61cda05fc1bb0bae052c218408d807a) (ReplayFast.packedGroup 6 0x10c52b828d0d9102d62ee809a80a3139c028408f86660242039c5791dd901b647381d703a633fa021c4b5025900d602789d4804f009c1a640178082066200ac04f055d004e0de8f48801f0ab465581710dee1bba002ca5314aa0014020803500260054160800f14ae0e642a683d707d50056020800500fa24d401a84d3005617cc00b82b7002a291200bc01714ad00d6002806d0025005e02084ed04050016002803500560afc8a540058082001400b804302ce01b620f84170731010e0158043112235aa021c07d0056134c2f98d6b1ade058c2088184806b010c01a88908087134c7518935020603f424985db0826107c1cc4005800a134c02080431b0e2eca021c2c1057e038c15f84d3006a19cc6f14035881e058a002c04100fa134c01a8d19000a00aa01ac04100fa005c08d835a802f24d402082c1057e295c2ed80730312005c45185db0316295400bc5db0aee17dc1dc8401149d005600985db01fa00541dd8297058a294c3a784150771005600982b305820afc52b85db01fa062452280ed14a9004e00f84d3002a3464015800f00260d7c68c804f002e33f2016c0910006068200bcdbf1a55005602084d3002e00b4159800f052a005400f80350ba60a1c13f8285043a093c1fa80e71ff202b418f9014806b07442e98a7f061a38dc2ae863d054634e200ac4d3002a005a016c01700822ecc01584d30345005e49a8a550082294c01a8043031e005c015802c8087010444c403594a6182c1dd80350be2166c39686f5221a294201aca530776010485a8035113e0bfc440854d00560b04452403594a20bfc592854d00560b0452b402d9766105452b81850a9a085200bc04114a6295430582c1057e003c52b914b07ae153477a81f4802b174c14a827f008205f42698e87057e38443ab826919b63aaa009c29509a6174c13f801f1a4633f42e282670d0a33b2008c04110d1003e00f82bf0582004400780410026154c10b85e28027044c2cb40118226159c24985db020e0d2a007c1130ace01042698d191a7633b43ed89ba800b0a542698d35001e00143b5400f89a634d414a8041033e0acc2078707066a1b2c18d82f51f0a406c68681290f2208d41a6824f0a71001e1bf88e080073d6c001820700da0054003800f0386134c14a843f0f960cb410c8392801f004400783ec8023000c003820700da134c19688910725003e00180071996081c00a81dd001a2e343e5835f00da2374016801107820b741708dbf0d5238143678381016a383420c906a800f0874001806d199623741038043005a005c00a8013002212140b280fb02260d7c070803507460ff42c88991105e20b45028a55031205640f188f501d2023c16e86ff017e001c16f8dbf1e26019409780bd0b9e17443598c270912122c0078141074900d60e188d1052a04ec159828507ea039c7fc822901f1001e07f8e071a263a3c01a8591088a001a07fc447094103ee70a8ead1d2635c4211870881c305ac1e040039996005c10e8f5b01c207c42388f5b01c200f40088293051e000c509861b05310386070821d0026036436c40e182ca3d6c665820700da00441478293037216ac08985d30afe0e4c207852e81b3138c272813281ab05dc1348490815b060c145405d80ba3eca036c0d9015a004c008828d051e000c036821d01aa134c16082b301c20b4c3d281870eb2090c33e85d30a9a2ebc1f540e1815a01b406c8003002a004c14c82550172186c14280fb01c103e60db85c10a7101b606c828f051a02b4021801500260afc089821d05820acc07c8521146e1b64196806d03ca1c1c1be8311086501b615980f900da0a1c11480e7067e03ee1fd853881f3148c7d9875881b3036405682bf0ce5036605680d905660b0415f81d881b30a4c06c40e391220d7206cc0ad057e0a5404682b3000603e451f8899148a272449a811d0181035615f80ad84e202b205dcd4b1c16381c0888ca281630acc160875c80bf468c02f40af80560a341cb40ad8056013c6fd409f8042038a035c25707050106020806b01620afc06c8293003e0a3c159832f013e0cc406a85c31e6e02b42e987b90db1027e16089cd14921cfc5218189058e050c05d811d01aa1a8404f817a808301ac05882c101fe0a3402082b309a9010607f828d01f6046406c806b057e0b0415980af0eba03f4093854d008218ea093cb1d13062cda07fc32f052a007c07d80ff0232181c06c806b057e02c45bc8a0114a215340c480fd0536234477a8b6f04fe2d9c19282391e8a07ba057c003015e0ca208cc06b01620b041978b7a822b03f408e857304ae462417240ff865e02c41988b7681db16d41f88fac81b302c4197898c8163036403582c1066202c40768297057e24845038a050eba153414685db05fd03b615982bf13ed02c606c806b058202c4159897b167215dc59b40b181b201ac16080b1051a10d463186c881630a5c0aa80d901f610d403582c10662007c14a80d5064a02b40588433043a2344169834481b301ac149801f051e0acc06c893512e203b44bd40d98526007c15982c101b2295c58f80ed16710366149801f057e0acc06c89f1139227dc076c257011a0acc06a80b10b8603b40bb40d985661efc0f383bb078a318c5888b2f165a15fc06a809f03060e8481487c28177050c533406b80d602ec149828f00aa)) (q (ReplayFast.packedGroup 6 0x2c602082c103f900fe01c8041016221a447a910d079e1bc437786430b7600fc0fe859d09760c4c20388ee816300e4052801b012602c41dd86cb10fe224480d80c1019618cc2dd859303da262a060c04100ce09247c940b180720294049801b016203044c88c690de618dc80683231309030601c801b00ce2954886860d0de618dc066817522961182058c0930036031452a80c91321029600d8041115a118c4a48aa51766183477681371d81028600d8f0f06462d4a01cc0a5065a02c41af80c1001a148c281850520ba26cc7d982930386144400d828d01a629fc2c7815f0072024401b844b0141034e0608331003603742738799001a148c06e87b1038614440698d8707f9034e01b80d3047616cc72a40d38f06221c3c340c1801a148c7d98293057e0ad414685150c9102c6149801b07d2159c06940a58526006c20f832d0836094c08980c70bf1022e04580a51405022e02088f301162ddc0608b61083e0afc5bf80ed02f22df2052c08b16ee03045b08155020e02945be83c91f5202c42e540a5808223cc060801b0526263c08980a514a5022e060808b01f60afc501804105820acc14788f3018e2dfc59a88cb163503ee04580ed851e0a4c08c408b81162a8c06084150ace2df45b0854f08b50306020840f16ee23cc0c9840516e2106c5bf8ff7083a1bbc50185bb028a27a46318aa305662cd2058c14312a102be2c68f6e815b11e436187110255028674a8e8d0b663a8a04bc19f01b215ba046c191032621a2045c403025a2dc40588b7d0536263a038c32316ad01761eb8b6c808b09840688278806b152c10e81f32161006e0208045014200d4015805d00e2148c4d98501015a174c0c3801b0d1101c602e8045006a00ac15980710306022c1cd84f91ff21c2a038c05d006a00ac16082b3008a027c03e82bf021202bc0468295087e02ac04b839b16aa13cc18781d1037a03f48548070815f00d4022802b057e226452b8a452296272449a80c10c76047408f854d01da28fc526846714a902b6050803500560b0415982bf065a10ca02ec035043a00aa022c0a1006a00ac03e82bf033e0acc1968fb3058210cc10e805d052a011405c8229142a1c1c31180fb07ce0d4c05640458a0e01740d884f7067e04247d082870efa01140a68f5e814300d405080af051e0012057c035014200ac44c82b3148a28fc15f89c9126a04740a040a1806a023414a80a1049602ba050c04f154600d4529808d05662cd41608b7f16fa181452988f310520afc501829d03162c6c16b8b61131e02842bb829b16d22ddc1108b70825b0b045bf40b1857e280a057c28f009e22b415988db11e623d43058869015e02c416082bf11ee22142a685b505361e6c477840111d502c647a860b10d223c41e780b1215e2212058c04f057e22b2057c143028e221420688ee806b0a4c01a800d0d8d00d6146812f015e013c1498035027a0acc15b82b5154a2a0c4ea8aa707e60a6c81f8401153d00d6149828d025e013c09d80b1006a06240968a8d166e2cd458888db0582182c2b98133023a23a414d8b2d08022cc2096c0b1006a06240a482c1025a050408e8b1d16362c7c30582d705362c542008b168293013c4568aa5073a2a0a058c04f083e0afc2f54035816200d209dc293051a04bc057804f11e22c645508b7916660afc09d413d809e0acc550412f809e252414682b3052604ba057c293015e0a34159812f051a0a4c09e8b1d163623341e7910d0de21bbc32185bb02922c7c20f825913e1052688686ef0e3e1bc439483cf0a9a0efc28b82fe827b10d414980af051a0acc09e811d189a23d40a08a05083e1b24640842c828303f4060413d966e313458840af852610d4057413b873a2802099cb1f073a2ce2097c99105821802096c8cd11ea236c14e88f6825701043b84129850214aa093c13113321b841e94125851a221a091ce131d5a09b46dc409d8afe027208dc06d1a71022600e8125094500f6267803d011102d683c8d4d04b9027e2d28483016a027a084c003021102ce67382671a3d001e2018006811f0ffc835405980b2023a026c07516be23ac5b0804d01660adc159811b0246468c55a848d0291048e5b0804d11d602cc15b82b31fa6046e5068ba313a902ce4fd828f130e046c0918b3f16260b0408e8a8f048a02ca091cb610c1e261c0a185de823732ac3788643051e318c58980fd023a09dc059c293148d013615f80b3009a0a4c525404d930e070c046806700fa013203ac41700e902ce149828f00aa226a03ac9fb130e03f4149811300ea226c046811a80eb0a3c1498113130e02cc08d802b056601d208dc29306261ada059c08d014b019c35b40a182860b1c0338605031615c408f83c71fb61cac1cf8559016618fc25784b30a8a0284052869b060a0b4426f8ff48233015452941119b1e07546db40ff80aa0a5207dc5a303bd03e608389c881a721fc1b3405f81a6017a073c0e7069103b61f78a4a81cf0cb4529408586060814042855680b7294c0cf805b057e07da02dc2b5057e0a3c22e805b089e117c06c85ec81c7338c688826719e5032603382bd01fa0322021c04301c3010447b404381c2010c5bf40e181c20a342c686c881c32dec306858d14ae019c070823f15e62dec7d98323142a200414a89ad16d903865bd83cf0246295a021cb7b0b1a) (ReplayFast.packedGroup 6 0x1aa02ec04316f60384006828d051e295c00a8b81096a361402e8d3480f301940068103027218fc348806b051a0a3c52b91a5170101ae14b806500862dec58f8257036a2e545b68b8107b602d4690406581c2046403280a300f22dd40468b39028e03840c7828d05262c7c0358b80811b01e45ba811900ca0384051800d0596063c1468293163e2e0433f811d0fb20bb40a282b5140d01e608c80e1031e010c5bd800d051a0a4c58f8b810cfe15cc08e88e908022d92032c0e100ca0464033818f00862dec41a8833001a006c1468293163e105c5c0867f059215cc08e8a07000203f417887d922e601e425684b10a260bcc2a384d917d5010e0218993086a0384006829314ae0a3c58f80cf15e60254003408b9f76001a021c4350d76022c1dd8042811703840068b810326006c09084b5051a295a031c0631701020601c810301010036006808a810b0034079404d801a0132040c00d16c101fe0068aa280ef003408b4005801a0012037c00d171901b600683b680c700340734061801a25a202dc00d1355014e0068974808f00344954045801a2c2a01fc00d160900f600689ec807300344df4033801a2c32005c8df0ba63bbc332866f1b7e078c1fe8d131ca6002c0e4402f84da0062012c00d1c05006600c80250c420fe2012c0011c2a009474940199d26385400c81c3000200963848d70803300347018e150df6009468e845b003100961b88e930ede397c86086a90c26009400684d301520a4402240259d4e3a642c18b2102a20d647504019801a0dc47538e150df62374749863b00c604c44cc8dbf0d5e00fc371849d01b6082407a84cd1d3202bc7504015801a134a003c00d021100060038d1b00a20002003c0251d4a001c70984750066018c08d8ea900023a440468449040e083c35486b30d56184c3138615034e3a5c00c8ead002a397401782a7055200e401e896107b2158201ec28703f208ac1b5403980c2129c03b81c104561a9417483af027d00be7098033000e11d474884490d66189c3548613004a3a94031811b1d521aac30a81a71d2e005472e8061094e000404680191d5a083c1038efd12fa10bc0df82930ac100567488d6f000e018c08d8e131d52005411e40199c263a4422486ab0c2a001c031811b011a083c0128ea51d52000405f811f003100967ad8000800f000404f8ead000e02fc006820f040e1f8c34f819b051a0a3c0234007801a3a4470984490d6619b404f85ff1d5a0b9c0b081c3017e397410483b68003000475480251c2500066dc80011d5a09b47094001800e12ac21c8e131d2224040a785350001002e0058cb0800300040038d1b1ade1f8c00a84b91cb900066dc8e911c26001c036826d1d5a346c00090bf1d4900966dc809f0049001e00f81c3000e048a012c26d1d59001e7098e91000e36fc0a7853501d61f8c13140079b723a441b48e9f06de3a941af80eb000e026200cc0e91cb9005624780bd018600bc024819718de01fc74882cf1e261ba464f80290c161aa43378cb1035a047428e87150e361a540bd8b9501be0202007c6ff033614ea006c015001a00e414a400d80320a3c0068039065a144402a805b001d0066012828f001a00e419682bf00de148c22e80190a02034c0294025804a0acc1918039098612fc2d4803d0b420a3c290821d012e036404240258b420a3c00680390a22015402d82c50a420092090cb25127e17c40c04117822e24d2080c01f0201047e2c881ce8203006c08040f18312349201ac21d01e200d2007c00f14ad03c6078822d072101be22e8fb300dd04664c98a5700ce0382046c3d11d210106020808c81e701040794075808201d2026c0410099014602080508213010419a41018082086a07dc041062503b60cf858081d7010427340e78082040206ec0411f25035e0208120804b067c01240d3833e185a066c0411765032e0208f1a8193010443340c5808222f2060c04110f102c602088be814b010446340a1808221ba03ec04110c901ce020885c80e301044384027888a0e5200cc51101ce0036160800d013e00647d98523041e0adc28a4019801a027c346819f0032107c29185030a02073481f81132346035c6da4019801a027c0cf85a700310036889800d05820adc7d985230a2a1a3482e85cd006e009c2d5837100e2106c12940718a223a347528e9b1ce213840fd4027883e110420d83e9064e01541498a21010e084a006c415083610f4160841b07da0034015801f0662009a01fc4910a7609b4009402786e2086a00ac32d0029003e0208899139229440078a20802b005415f828f002a00e40138039007e0c2c4d682b50f223ecc28382f9015607fa021cb810086264a01fc6cb07ce360a013c0a51541005614780390036010401f8a5111e228045bc818b00fa263403380a10c6a190c7ed8b670b12005456d827d19c60eec43f8003004e043a00ac03f0082263401c8a5111e2019c500818b014218d43218aa1008223c44c6806714022b6c13b816f002900fe01c803f140a0104442819300360c3c0398920807f00fc03889910582264c8d0854d10fe416c202898a80e300fc0588039008201f40c6801b0182295403380fd19c6000c08780eb00e218d432182bd0776143a038c01b1e1e01c2060c0b1031a00e400d83cf00e6019c160835c80e74434379863700e5))) (q (q (ReplayFast.packedGroup 6 0xe406686fe8043006c0098ccb0042002c01c86ff03aa009c01784f3093a007410e8055057e0acc1cd822901ca0bbc016402f801600e406a402d802600746658021001600e437f81d5002a009a009c021005e027c01681d103a6004a016c02f013e002c01c802d0cea075407b402f801600e437d81d119c90086002801d804200740058039005a00bc00e804f0386002c480849a805f027c5308603092a2d52016c00b0df6027c3ab4027801600f200ec01d0043332c0e1801b00160004392870905b9007602781c3003a013c01c8ccf17fa199c30a866b0d62002c65087870bca145c0138904803b240400580390165004e00580391ed5002e0058165003a002c0098b3b0542044c207808a803b002c0b2800b002600b4010801d01fe0012016ce7308b22cec0e0828900b1008600580131ce6114429e803903c60a4c04d401d805a002a009c28d04fe00142e9828f0029002e009809f0042002c01f81ae801700840278013013e00bc29a85430072333c00d8033110e41dc29e80d1003a1bac17e86590ba6002c03482b901f100ce13f80328043004c04f802f0a6a00e40f184e901ea029c13f84b9054201040d782471f7602240104041813e00e40f180a7003a09fc07a804f0a6a150c35286ad0b1e142402b801b00d2031c20b808a807f0824019402180c617840108535224600e40f1828d09d20654285402fa17e004e027803900361e0c29d802f120204440e18039003600bc29d8013041201b201ec4f51d5500e601c80510036013c31089010f0d00e60758621000a04940288621009e006c2364011801a0044007800500823d02019c5d3000b00cc02180048067013c51080390066294400b89c918c60acc5224039809e114a019c04f05822882007c00f0566014a007cad90066013c01e800f1466250c4b6803f12d60a3401c403f80860afc4b38c63123900f6160894280730a744ad40338066005c01c8415009e0b0453d4039801e28cc1498038806700f42e6800f146600cc149803e8067003c0198a32807f003c519828d0c3d00ce1498032807b2b6401e8043008a181401f805c807b2b640218607007a02940c7804f14fa0afc4f782d70fb900f63038ad9007a13b453a803f801e28cc15f828d053a03144f0818f05360b5c567840115cd00f600d800080732bc4019803912da02c401980390c1a064c0078a33079e4434378828d0fb22b5a01cc41f041a003c519841f051a267407e8acb023a01ea019c033014a18240078a330082004414683cf04e60312019c00f146600cc01c896b051a2b5408e872f007900e60198039189a003c519828d159500e601c803d883a2b9a019c9e500663f4c631803d14fa0acc571403d8aee153482d806b12ca1014573403380be0112007c1c3001e257c51980670161003e029803f05820acc15f800f003e0afc519801b051e00cc2e9809f0a7600b437f4033803e006c0dc82650122038a007c01f1466006c02d800f021a12d4019803d00bf15dc030400f813e10fc007405b808a089c4f7403f80360b0415982bf007e007c207865d0cf100fe519801b007e2c244f5805b160e12d42a6801f1a32027c68e405b95be006c00f896701fa1adc1478b3b15a2095c6884053809e29d2023c0dd14a900ee2b3805e807300e420f803b00d60f242a7835f00e6011c4ec86f10e520fdc48f828d00ca166201cc54f0792016c01c86f10e520fdc029835f007605e42cc8081096a0a344a0405b80d60f2406080730cc2016a01cc3c903262764166803880a701ac1e4891f12f2198415a896e80770d7c2a7858d00ea159c31d8113086a0f2401d805307c60284206807106ae451a029c075007603041af854f0b1a159c31d811307921834029807d053a016e15a80c880a70d7c21a84370de21b5c1ba83371bbd00ee2a783c903261c64378872907ee00ec02986d706ea0cdc1af858d086a377c01d81930a9e16bc02d403b80ee2e8c2a783c903261c6437886d706ea0cdc306837706be163403a856700d610d41f48ee9010600ec77180ad0c5e41fa03bc54f0792064c38c86f10dae0dd419b872907ee0d7c2c68075086a25e46ef85af135d01d62c6854f079201ac30684370de21b5c1ba872907ee10d420f833706be247c6ef89250672102c493406b820e0f241af858d0a9e0554089863b0ace063421d86ef0b761bc439483f71f1201ac085828d00ed01ae15b896e80cb12d40434043882a100c2078417022601d400d806500d60c8402186250afe275c20a8b6b0ad614cc076406b881e0f6c83e4065882a100c207841700ea110400b85510226006c063863b013a36d46d7894b0fbd018e0c1812880bb013c03f405581b228da027c04f0002015400b84ed0019015620f841b018e444c3c6404385ee0b545728b450f5d005e4c980170086046402a828f163e047415f82b3140e2ce414f80f080ab005c021811914ae003400d8b81002a05a2021c28d05260afc58f8b81140e0acc59c877f04ae14fc3284017802e010c5bd805505262e041e6840f16c901560218b7b00aa0c840314055851e015452b4017802e2ce4032805d00862dec070801b082e281c1598aa70126334a02ec04316f6105c50380d7056603f43c68aa6802f010c5bd805d003e005c20b828d1702281c08a8b1e80bb0194070818f00f22d9402e8b1f098e) (ReplayFast.packedGroup 4 0x4e0018f628023014c0ed802f091e01040e18051006e3c4c00182c1057e0a341598017075603f43ae400f80a601040e180190df6003c0f180f500260144000846f1e321aa435586cf0c2a11fc1c79019005a432c2a682c1002d003e0e181db00a60064065802f091e065c000846f0082081c0288037059e3c6484486a90a9a151c331801709ba135c20a82bb0072008400740038006332c008809f00050046149801b004a0114020801f007e00c40988051052616341b7810107aa04d421a8011071e001c02b801d00aa0c7a012c5a700070a4c00d80010066014401e80251eb601141b6801f02ca11dc16d86a90d9e00fc001869901f60cf40878091011e016a019c293000a174c00d8053004a007c01f8001007a11dc7ad8045000601441b682db0d321aa400980ef0c262c0c01640258526006c000801908ee163402086fb00660094277805106e2126429d8127071e0544026403380361bec1598035051a00ca008c21f0021003e042800e8017002c05d405b8016041202cc21f0ef1015e284800e80ab02dc007405380163842028c00b1c0d01160058e0e8083002c6c7403f801633ca01ec00b1c2900e60058dfc805f002c6f6402d80163822013c00b1c15008610f8204803b02e400740139c1a002e00e80210056013c0098ccb0016)) (q (ReplayFast.packedGroup 3 0x10c0004003882a0006001804f051a0a4c0004005882e103c0034003809e001400f8003007d00060008720800f000401d4005800200aa001c0cd0003006c0018001002a014c0068007007e001425a8046800b00040024007803e0006000841f0e6a0022000c00700360002003cccb0011000601e80090002000c3e940019eb601140008007061a01441b6800a8013002404f8009038607840ee801b000602ac037804100a200bc00c86fb007e3c6402487cb0eee1aa4011825f0cde01640d540098036070c02080530002003c008803f03c6004c022813100a211bc65080290d52002402586b5005a29fc18690d1004d) (ReplayFast.packedGroup 0 0x10006001c0278004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26347 : (runProg 6 (evenMask 217) (s26347,get4 s26347 0) p26347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h76 h82 h88 h90 h92 h94 h96 h100 h102 h104 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1072,(R (R Z5153 u36 36) u100 100),Z1072,Z1072⟩,⟨(R u110 Z2375 110),(R Z6099 u70 70),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3260 127),(R Z7199 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4755,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u92 Z1370 92),Z5340,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2551 49),Z6447,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3545,(R (R Z7491 u88 88) u98 98),Z3545,Z3545⟩⟩,⟨⟨(R u26 Z473 26),Z4888,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1885,Z5493,Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R Z6763 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3774⟩,⟨⟨(R u79 Z750 79),(R Z4999 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 Z2169 110),(R (R Z5788 u36 36) u100 100),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3051 127),(R Z7026 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4568 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,(R (R Z5198 u36 36) u100 100),Z1130,Z1130⟩,⟨(R u110 Z2397 110),Z6167,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3351,(R (R (R Z7249 u82 82) u98 98) u101 101),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z305 15),Z4781,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1478 94),(R (R Z5378 u36 36) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2633 113),Z6584,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7556 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5644,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 Z2891 104),Z6813,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5038 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2217,Z5851,Z2217,Z2217⟩,⟨(R u92 Z3106 92),Z7055,(R u92 Z3106 92),(R u92 Z3106 92)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4648,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1189,Z5240,Z1189,Z1189⟩,⟨(R u110 (R u104 Z2491 104) 110),(R Z6231 u82 82),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨Z3433,(R Z7282 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z359,Z4806,Z359,Z359⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5414,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2680,Z6680,Z2680,Z2680⟩,⟨Z3668,Z7631,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z619 15),(R Z4936 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2105,Z5699,Z2105,Z2105⟩,⟨Z2961,(R Z6896 u70 70),Z2961,Z2961⟩,Z3880⟩,⟨⟨Z969,(R Z5056 u76 76),Z969,Z969⟩,⟨Z2246,Z5942,Z2246,Z2246⟩,⟨(R u127 Z3162 127),Z7101,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4735 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1285 u90 90),Z5297,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2535 113),(R (R Z6364 u88 88) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,Z7329,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z424 1),Z4845,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1736 u36 36),Z5451,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z6732,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3726,(R Z7807 u101 101),Z3726,Z3726⟩⟩,⟨⟨(R u110 Z704 110),(R Z4958 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z2138,(R (R Z5771 u36 36) u100 100),Z2138,Z2138⟩,⟨Z3008,(R (R Z6930 u70 70) u118 118),Z3008,Z3008⟩,Z4044⟩,⟨⟨(R u92 Z1016 92),Z5089,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6028,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u110 (R u94 Z3222 94) 110),Z7162,(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4484,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1077,Z5167,Z1077,Z1077⟩,⟨(R u110 Z2381 110),Z6108,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3267 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4761,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,Z5350,Z1381,Z1381⟩,⟨(R u49 Z2595 49),(R (R Z6540 u98 98) u101 101),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3563,(R (R Z7499 u88 88) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z481,Z4896,Z481,Z481⟩,⟨(R Z1894 u38 38),Z5505,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),Z6774,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3800⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2178,Z5828,Z2178,Z2178⟩,⟨(R u127 Z3063 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4117 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4577 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z5203,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6179 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z318 15),Z4786,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1482 94),Z5393,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2645,(R Z6607 u101 101),Z2645,Z2645⟩,⟨Z3632,(R (R Z7564 u88 88) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z557 79),(R Z4917 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z2065 104),Z5650,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2926 49),(R Z6843 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3860⟩,⟨⟨Z922,(R Z5043 u76 76),Z922,Z922⟩,⟨Z2224,Z5858,Z2224,Z2224⟩,⟨(R u92 Z3117 92),Z7077,(R u92 Z3117 92),(R u92 Z3117 92)⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,Z5254,Z1198,Z1198⟩,⟨(R u49 Z2519 49),(R Z6256 u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3439,(R (R Z7290 u82 82) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z374,Z4812,Z374,Z374⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5431,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2691,(R Z6704 u118 118),Z2691,Z2691⟩,⟨Z3684,(R (R (R Z7746 u98 98) u101 101) u118 118),Z3684,Z3684⟩⟩,⟨⟨Z643,(R (R (R Z4942 u36 36) u76 76) u100 100),Z643,Z643⟩,⟨Z2110,Z5704,Z2110,Z2110⟩,⟨(R u26 Z2972 26),(R (R Z6902 u70 70) u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3885⟩,⟨⟨Z974,(R (R Z5063 u36 36) u100 100),Z974,Z974⟩,⟨Z2254,Z5968,Z2254,Z2254⟩,⟨(R u127 Z3166 127),Z7106,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4276 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u26 Z1297 26),Z5309,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2539 113),(R Z6380 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3491,Z7385,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4860 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1783,(R (R Z5467 u36 36) u100 100),Z1783,Z1783⟩,⟨Z2755,Z6742,Z2755,Z2755⟩,⟨Z3739,(R Z7848 u118 118),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z728 15),(R Z4963 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2145,(R (R Z5776 u36 36) u100 100),Z2145,Z2145⟩,⟨(R Z3015 u90 90),(R (R (R Z6949 u70 70) u88 88) u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4062 u76 76)⟩,⟨⟨Z1027,Z5097,Z1027,Z1027⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6036 u70 70) u82 82),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3235 63),Z7171,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,Z5187,Z1083,Z1083⟩,⟨(R u110 Z2386 110),(R Z6132 u98 98),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3317,(R (R Z7212 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z258,Z4766,Z258,Z258⟩,⟨(R u92 Z1429 92),Z5359,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2606 49),(R Z6552 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3572,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z507 u76 76),Z4900,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1990,(R (R Z5588 u36 36) u100 100),Z1990,Z1990⟩,⟨Z2859,(R Z6793 u88 88),Z2859,Z2859⟩,Z3817⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2191,Z5834,Z2191,Z2191⟩,⟨Z3085,(R (R Z7043 u82 82) u98 98),Z3085,Z3085⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4584 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5207,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6196 u82 82) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,(R (R Z7263 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z334 79),Z4793,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1493,Z5400,Z1493,Z1493⟩,⟨Z2658,(R Z6620 u101 101),Z2658,Z2658⟩,⟨Z3639,(R Z7594 u98 98),Z3639,Z3639⟩⟩,⟨⟨Z580,(R Z4921 u76 76),Z580,Z580⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5667 u36 36) u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6862 u101 101),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨Z949,(R Z5047 u76 76),Z949,Z949⟩,⟨Z2236,Z5870,Z2236,Z2236⟩,⟨(R u63 Z3126 63),(R Z7086 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4692,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1207 u32 32),(R (R Z5273 u36 36) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u113 Z2527 113),Z6276,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R Z7307 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z379 u40 40),Z4833,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5439,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),(R (R Z6714 u70 70) u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3703,(R Z7758 u98 98),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z660 79),(R Z4947 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2121,(R (R Z5762 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u26 Z2984 26),(R (R Z6908 u70 70) u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3978⟩,⟨⟨Z982,Z5073,Z982,Z982⟩,⟨(R Z2263 u36 36),(R Z5992 u98 98),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3188,(R Z7134 u98 98),Z3188,Z3188⟩,Z4296⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4746 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z5314,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2543 49),(R (R Z6396 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R Z7406 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4864 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1789 u36 36),(R (R Z5471 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2776 u38 38),(R Z6748 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3760⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2152,(R (R Z5780 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R (R Z6958 u70 70) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R (R Z4081 u36 36) u76 76) u100 100)⟩,⟨⟨Z1053,(R (R Z5117 u36 36) u100 100),Z1053,Z1053⟩,⟨(R Z2317 u46 46),(R (R Z6064 u70 70) u98 98),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3241 63),(R (R Z7178 u82 82) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4561 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1092,Z5191,Z1092,Z1092⟩,⟨(R u110 Z2390 110),Z6148,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3324,(R Z7218 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4774 u36 36) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1468 u30 30),(R (R Z5374 u36 36) u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2622 113),(R Z6567 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3579,(R Z7538 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4904 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u104 Z2009 104),(R (R Z5613 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2874,(R Z6803 u88 88),Z2874,Z2874⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5032 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2204,Z5843,Z2204,Z2204⟩,⟨(R Z3095 u28 28),(R Z7050 u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4624,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1183,Z5219,Z1183,Z1183⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z6212 u82 82),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3397,(R (R (R Z7270 u82 82) u101 101) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z346 79),Z4797,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1534 94),Z5406,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2669,Z6656,Z2669,Z2669⟩,⟨Z3649,Z7622,Z3649,Z3649⟩⟩,⟨⟨(R Z589 u28 28),(R Z4931 u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2084,(R (R Z5671 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z6881 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3876⟩,⟨⟨Z964,(R Z5052 u76 76),Z964,Z964⟩,⟨Z2241,Z5890,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1242 26),Z5292,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u113 Z2531 113),(R Z6312 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7315 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z411 1),Z4837,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5444 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6728 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3715,(R (R Z7768 u98 98) u118 118),Z3715,Z3715⟩⟩,⟨⟨(R Z693 u46 46),(R Z4951 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z2133,(R (R Z5767 u36 36) u100 100),Z2133,Z2133⟩,⟨Z2997,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2997,Z2997⟩,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R Z994 u28 28),Z5084,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2271,Z6012,Z2271,Z2271⟩,⟨(R (R Z3203 u30 30) u46 46),Z7144,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩,Z4306⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4750 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1363 u28 28),Z5322,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2547 49),Z6428,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3510,(R Z7481 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z459,Z4879,Z459,Z459⟩,⟨(R Z1813 u100 100),Z5488,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,(R (R Z6756 u82 82) u101 101),Z2806,Z2806⟩,Z3764⟩,⟨⟨(R u15 Z737 15),(R Z4990 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u110 Z2163 110),(R (R Z5784 u36 36) u100 100),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3042,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3042,Z3042⟩,(R Z4098 u76 76)⟩,⟨⟨Z1063,Z5135,Z1063,Z1063⟩,⟨(R u110 Z2328 110),(R Z6083 u70 70),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3253 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1074,(R (R Z5154 u36 36) u100 100),Z1074,Z1074⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6100 u70 70),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z7200 u82 82) u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z4756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1371 92),(R (R Z5342 u36 36) u100 100),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2569 113),Z6448,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3546,(R (R Z7493 u88 88) u101 101),Z3546,Z3546⟩⟩,⟨⟨(R u26 Z475 26),Z4890,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1886,Z5499,Z1886,Z1886⟩,⟨(R u127 Z2837 127),(R Z6765 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3793⟩,⟨⟨(R u79 Z751 79),(R Z5000 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2172,Z5818,Z2172,Z2172⟩,⟨(R u127 Z3056 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4113 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4572 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1153,Z5200,Z1153,Z1153⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3352,(R (R Z7251 u82 82) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z308 15),Z4782,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1479 94),(R (R Z5379 u36 36) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2634 113),Z6592,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R Z7558 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z531 15),(R Z4914 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5647,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),Z6815,(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,Z3854⟩,⟨⟨(R u26 Z875 26),(R Z5039 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2218,Z5853,Z2218,Z2218⟩,⟨(R u92 Z3107 92),Z7065,(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1192,Z5243,Z1192,Z1192⟩,⟨(R u49 Z2510 49),(R Z6232 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,(R Z7284 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z364,Z4809,Z364,Z364⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5415,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2684,(R Z6684 u118 118),Z2684,Z2684⟩,⟨Z3670,(R Z7632 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z621 15),(R Z4937 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2107,Z5700,Z2107,Z2107⟩,⟨Z2965,(R (R Z6899 u70 70) u118 118),Z2965,Z2965⟩,Z3881⟩,⟨⟨Z970,Z5057,Z970,Z970⟩,⟨Z2248,(R Z5956 u70 70),Z2248,Z2248⟩,⟨(R u127 Z3163 127),Z7102,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4273 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4736 u76 76),Z141,Z141⟩,⟨(R Z1286 u90 90),Z5299,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2536 113),(R Z6368 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,Z7331,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z426 1),Z4846,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1737 u38 38),Z5452,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6734 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3729,(R Z7811 u101 101),Z3729,Z3729⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R Z4959 u76 76),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨Z2139,(R (R Z5772 u36 36) u100 100),Z2139,Z2139⟩,⟨Z3012,(R (R Z6932 u70 70) u88 88),Z3012,Z3012⟩,(R Z4052 u76 76)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5090,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2291 u76 76),(R Z6031 u70 70),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u63 Z3232 63),Z7164,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4330 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4488,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1079,Z5175,Z1079,Z1079⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6112,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3269 63),(R (R (R Z7207 u82 82) u88 88) u101 101),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1393 u95 95),Z5351,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2596 49),(R Z6547 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3564,(R Z7500 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z492,Z4897,Z492,Z492⟩,⟨(R Z1896 u38 38),Z5506,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),Z6776,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3810⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 Z2181 110),Z5831,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3068,(R Z7037 u82 82),Z3068,Z3068⟩,(R Z4119 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4579 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,Z5204,Z1168,Z1168⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6180 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,(R (R Z7256 u82 82) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z320 15),Z4787,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1483 94),Z5395,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2647,(R Z6608 u101 101),Z2647,Z2647⟩,⟨Z3633,(R Z7565 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z562 u76 76),(R Z4918 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 Z2066 104),Z5651,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2929 49),(R Z6845 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3861⟩,⟨⟨Z938,(R Z5044 u76 76),Z938,Z938⟩,⟨Z2225,Z5859,Z2225,Z2225⟩,⟨(R Z3118 u128 128),(R Z7080 u118 118),(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,(R (R Z5270 u36 36) u100 100),Z1201,Z1201⟩,⟨(R u49 Z2524 49),Z6260,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3445,(R Z7291 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R Z376 u40 40),Z4826,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5433 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2694 u100 100),Z6708,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3686,(R (R Z7747 u98 98) u101 101),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z648 79),(R Z4944 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2112,Z5705,Z2112,Z2112⟩,⟨Z2977,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2977,Z2977⟩,Z3886⟩,⟨⟨Z976,Z5066,Z976,Z976⟩,⟨Z2255,(R Z5973 u88 88),Z2255,Z2255⟩,⟨Z3175,(R (R Z7129 u98 98) u101 101),Z3175,Z3175⟩,Z4284⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4743 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1298 26),Z5310,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2540 113),(R Z6384 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z7389,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4861 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1786 u36 36),(R (R Z5468 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,Z6743,Z2764,Z2764⟩,Z3756⟩,⟨⟨(R u15 Z729 15),(R Z4964 u76 76),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2146,(R (R Z5777 u36 36) u100 100),Z2146,Z2146⟩,⟨(R Z3016 u90 90),(R (R Z6954 u70 70) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4064 u76 76)⟩,⟨⟨Z1046,Z5098,Z1046,Z1046⟩,⟨Z2295,(R Z6040 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z7172 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,Z5188,Z1086,Z1086⟩,⟨(R u110 Z2387 110),Z6136,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨Z3318,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z261,Z4767,Z261,Z261⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5360,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u49 Z2608 49),(R Z6560 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3574,(R (R Z7530 u88 88) u98 98),Z3574,Z3574⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4901,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1993,Z5591,Z1993,Z1993⟩,⟨Z2860,(R (R Z6796 u88 88) u98 98),Z2860,Z2860⟩,Z3823⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2192,Z5839,Z2192,Z2192⟩,⟨Z3088,(R Z7044 u82 82),Z3088,Z3088⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4585 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5212 u36 36) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3393,(R Z7264 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z335 79),Z4794,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5401,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2662,(R (R Z6623 u101 101) u118 118),Z2662,Z2662⟩,⟨Z3641,(R (R Z7595 u98 98) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z583,(R Z4922 u76 76),Z583,Z583⟩,⟨(R u104 Z2076 104),(R (R Z5668 u36 36) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2946 113),Z6869,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩,⟨⟨Z950,(R Z5049 u76 76),Z950,Z950⟩,⟨Z2237,Z5871,Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R Z7089 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1208 u32 32),(R (R Z5274 u36 36) u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u113 Z2528 113),Z6284,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R (R Z7310 u88 88) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u104 Z386 104),Z4834,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5440,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u100 100),(R (R Z6717 u70 70) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3704,(R (R Z7761 u98 98) u118 118),Z3704,Z3704⟩⟩,⟨⟨Z669,(R Z4948 u76 76),Z669,Z669⟩,⟨Z2125,(R (R Z5764 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2986,(R (R (R Z6909 u70 70) u82 82) u101 101),Z2986,Z2986⟩,Z3980⟩,⟨⟨Z983,Z5075,Z983,Z983⟩,⟨(R Z2266 u36 36),Z5996,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z3199 u30 30),(R (R Z7135 u98 98) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4298⟩⟩,⟨⟨⟨Z173,(R Z4747 u76 76),Z173,Z173⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5315,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2544 49),(R Z6400 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3501,(R (R Z7409 u88 88) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4865 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1791,(R (R Z5472 u36 36) u100 100),Z1791,Z1791⟩,⟨(R Z2777 u38 38),(R (R Z6750 u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3761⟩,⟨⟨(R u15 Z734 15),(R Z4987 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2156,(R (R Z5781 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨Z1057,Z5120,Z1057,Z1057⟩,⟨(R Z2318 u46 46),(R Z6068 u70 70),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3242 63),(R (R Z7180 u82 82) u101 101),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4563 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5193,Z1095,Z1095⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6152,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3326,(R Z7222 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z272 u38 38),Z4777,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1469 u30 30),(R (R Z5375 u36 36) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2623 113),(R Z6568 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,(R (R Z7541 u88 88) u101 101),Z3589,Z3589⟩⟩,⟨⟨Z512,(R Z4905 u76 76),Z512,Z512⟩,⟨(R u104 Z2010 104),(R (R Z5614 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2881,(R (R Z6804 u88 88) u118 118),Z2881,Z2881⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5034 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2209,Z5847,Z2209,Z2209⟩,⟨(R Z3096 u28 28),(R (R Z7051 u82 82) u118 118),(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1185,Z5220,Z1185,Z1185⟩,⟨(R Z2477 u46 46),(R Z6216 u82 82),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3399,(R Z7278 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z353,Z4798,Z353,Z353⟩,⟨(R u94 Z1535 94),Z5410,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2670 u36 36),Z6664,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3651,Z7624,Z3651,Z3651⟩⟩,⟨⟨(R Z590 u28 28),(R Z4933 u76 76),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2089,Z5685,Z2089,Z2089⟩,⟨(R u113 Z2955 113),Z6882,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3877⟩,⟨⟨Z965,(R Z5053 u76 76),Z965,Z965⟩,⟨Z2242,Z5902,Z2242,Z2242⟩,⟨(R u127 Z3152 127),(R Z7094 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4732,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,Z5294,Z1274,Z1274⟩,⟨(R u113 Z2532 113),Z6328,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R Z7317 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4839 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5447,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3716,Z7782,Z3716,Z3716⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4953 u76 76),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z2134,(R (R Z5768 u36 36) u100 100),Z2134,Z2134⟩,⟨Z3002,(R (R Z6916 u70 70) u82 82),Z3002,Z3002⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u92 Z1004 92),Z5085,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2274,Z6020,Z2274,Z2274⟩,⟨(R u110 Z3209 110),(R Z7151 u101 101),(R u110 Z3209 110),(R u110 Z3209 110)⟩,Z4308⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4751,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1364 u28 28),Z5323,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2548 49),Z6432,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,Z7482,Z3517,Z3517⟩⟩,⟨⟨(R u26 Z465 26),Z4881,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1814 u100 100),Z5490,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6759 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3765⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2165,(R (R Z5785 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u127 Z3045 127),(R (R Z7000 u70 70) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4100 u76 76)⟩,⟨⟨Z1064,(R (R Z5150 u36 36) u100 100),Z1064,Z1064⟩,⟨(R u110 Z2331 110),(R Z6084 u70 70),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3254 127),(R Z7187 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4468,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1075,(R (R Z5155 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z6103 u82 82),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3265 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4758 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1375 92),Z5345,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6536 u98 98),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3547,(R Z7496 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u26 Z476 26),Z4892,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1892 u38 38),Z5503,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),Z6766,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3794⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 Z2174 110),Z5819,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u127 Z3061 127),(R Z7030 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4115 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4574 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,Z5201,Z1154,Z1154⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3357,(R (R Z7252 u82 82) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z309 15),Z4783,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1480 94),(R (R Z5380 u36 36) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2635 113),(R Z6596 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R (R Z7559 u88 88) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z551 79),(R Z4915 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5648,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3856⟩,⟨⟨Z887,(R Z5040 u76 76),Z887,Z887⟩,⟨Z2219,Z5855,Z2219,Z2219⟩,⟨(R u92 Z3112 92),Z7067,(R u92 Z3112 92),(R u92 Z3112 92)⟩,Z4190⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z4660,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1194,(R (R Z5248 u36 36) u100 100),Z1194,Z1194⟩,⟨(R u49 Z2514 49),(R Z6240 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,(R (R Z7285 u82 82) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z365,Z4810,Z365,Z365⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5416,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2686,Z6685,Z2686,Z2686⟩,⟨Z3680,(R Z7736 u98 98),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z622 15),(R Z4939 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2108,Z5702,Z2108,Z2108⟩,⟨Z2966,(R Z6900 u70 70),Z2966,Z2966⟩,Z3882⟩,⟨⟨Z971,Z5058,Z971,Z971⟩,⟨Z2249,Z5960,Z2249,Z2249⟩,⟨(R u127 Z3164 127),Z7104,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4274 u36 36) u100 100)⟩⟩,⟨⟨⟨Z146,(R Z4738 u76 76),Z146,Z146⟩,⟨Z1287,Z5307,Z1287,Z1287⟩,⟨(R u113 Z2537 113),(R (R Z6371 u88 88) u101 101),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z7359 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z434 65),Z4847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6735,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3733,(R Z7835 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R Z4961 u76 76),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z2140,(R (R Z5773 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z3013 u90 90),(R (R Z6944 u70 70) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4058 u76 76)⟩,⟨⟨Z1023,(R (R Z5092 u36 36) u100 100),Z1023,Z1023⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6032 u70 70),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3233 63),(R Z7165 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4332 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4492,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1080,Z5177,Z1080,Z1080⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6116 u88 88),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3270 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4764,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z5353 u36 36) u100 100),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u49 Z2597 49),(R Z6548 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,(R (R Z7526 u88 88) u98 98),Z3566,Z3566⟩⟩,⟨⟨Z503,Z4898,Z503,Z503⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R Z6777 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3813⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2186 u98 98),Z5832,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3071,(R Z7038 u82 82),Z3071,Z3071⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4581 u36 36) u100 100),Z35,Z35⟩,⟨Z1171,Z5205,Z1171,Z1171⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,(R Z7260 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4789 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1490,Z5397,Z1490,Z1490⟩,⟨Z2652,(R Z6611 u101 101),Z2652,Z2652⟩,⟨Z3635,(R (R Z7566 u88 88) u118 118),Z3635,Z3635⟩⟩,⟨⟨Z569,(R Z4919 u76 76),Z569,Z569⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5665 u36 36) u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6847 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩,⟨⟨Z940,(R Z5045 u76 76),Z940,Z940⟩,⟨Z2229,Z5864,Z2229,Z2229⟩,⟨Z3124,(R Z7082 u88 88),Z3124,Z3124⟩,(R (R Z4216 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4676,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1203 u32 32),(R (R Z5271 u36 36) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u113 Z2525 113),(R Z6264 u101 101),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R (R Z7292 u82 82) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4828 u36 36) u100 100),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1659,Z5436,Z1659,Z1659⟩,⟨Z2695,(R Z6711 u118 118),Z2695,Z2695⟩,⟨Z3688,(R Z7754 u98 98),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z657 79),(R Z4945 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2113,Z5706,Z2113,Z2113⟩,⟨(R u26 Z2978 26),(R (R Z6904 u70 70) u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z3974 u76 76)⟩,⟨⟨Z977,Z5069,Z977,Z977⟩,⟨Z2258,(R Z5975 u88 88),Z2258,Z2258⟩,⟨Z3177,(R Z7131 u98 98),Z3177,Z3177⟩,Z4288⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4744 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u26 Z1308 26),Z5311,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2541,(R Z6392 u88 88),Z2541,Z2541⟩,⟨Z3496,(R Z7395 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4862 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1787 u36 36),(R (R Z5469 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2768,Z6745,Z2768,Z2768⟩,Z3758⟩,⟨⟨(R u15 Z730 15),(R Z4965 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2150,(R (R Z5778 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z3017 u90 90),(R (R Z6956 u70 70) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4072 u76 76)⟩,⟨⟨Z1048,Z5099,Z1048,Z1048⟩,⟨Z2313,(R Z6052 u70 70),Z2313,Z2313⟩,⟨(R u63 Z3238 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5189,Z1088,Z1088⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z6139 u101 101),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3320,(R (R Z7214 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z269 u38 38),Z4768,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),Z5361,(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨(R u49 Z2610 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z7534 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4902,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z2001 u40 40),(R (R Z5610 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2863,(R (R Z6798 u88 88) u101 101),Z2863,Z2863⟩,Z3828⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5029 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2193,Z5840,Z2193,Z2193⟩,⟨(R Z3093 u28 28),(R Z7047 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4587 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5215,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2454,(R (R Z6203 u82 82) u101 101),Z2454,Z2454⟩,⟨Z3394,(R (R Z7267 u82 82) u101 101),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z340 79),Z4795,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5402,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2665,(R Z6627 u101 101),Z2665,Z2665⟩,⟨Z3642,(R Z7596 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R Z586 u28 28),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5669 u36 36) u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2947 113),Z6875,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩,⟨⟨Z960,(R Z5050 u76 76),Z960,Z960⟩,⟨Z2238,Z5872,Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R Z7090 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4700,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R (R Z5275 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u113 Z2529 113),(R Z6288 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R Z7311 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4835,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5441,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2699 u100 100),(R Z6718 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3708,(R Z7762 u98 98),Z3708,Z3708⟩⟩,⟨⟨Z671,(R Z4949 u76 76),Z671,Z671⟩,⟨Z2130,(R (R Z5765 u36 36) u100 100),Z2130,Z2130⟩,⟨Z2992,(R (R Z6912 u70 70) u82 82),Z2992,Z2992⟩,Z3986⟩,⟨⟨Z986,(R (R Z5078 u36 36) u100 100),Z986,Z986⟩,⟨(R Z2268 u36 36),(R Z5999 u101 101),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7136 u98 98),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,Z4300⟩⟩,⟨⟨⟨Z179,(R Z4748 u76 76),Z179,Z179⟩,⟨Z1341,(R (R Z5317 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R Z6412 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R Z7421 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4866 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1809,Z5481,Z1809,Z1809⟩,⟨(R Z2778 u38 38),(R Z6751 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3762⟩,⟨⟨(R u15 Z735 15),(R Z4988 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2159 u46 46),(R (R Z5782 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3036 63),(R (R Z6995 u70 70) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4092 u76 76)⟩,⟨⟨Z1058,Z5124,Z1058,Z1058⟩,⟨(R Z2319 u46 46),(R (R Z6071 u70 70) u101 101),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3245 63),(R Z7183 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩,(R (R Z4432 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4564 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z5195,(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6160,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3327,(R Z7224 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z273 u38 38),Z4779,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1470 u30 30),(R (R Z5376 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2624 113),(R Z6571 u101 101),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,(R (R Z7545 u88 88) u101 101),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z518 15),(R Z4906 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 Z2013 104),(R (R Z5615 u36 36) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2883 u40 40),(R Z6805 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2212,Z5848,Z2212,Z2212⟩,⟨(R Z3097 u28 28),(R Z7052 u82 82),(R Z3097 u28 28),(R Z3097 u28 28)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4636,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,Z5221,Z1186,Z1186⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6224 u82 82),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3420,(R Z7280 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z354,Z4800,Z354,Z354⟩,⟨(R u94 Z1536 94),Z5412,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2671 u36 36),(R Z6668 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3661,(R Z7625 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R Z591 u28 28),(R Z4934 u76 76),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2095,Z5690,Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩,⟨⟨Z966,(R Z5054 u76 76),Z966,Z966⟩,⟨Z2243,Z5930,Z2243,Z2243⟩,⟨(R u127 Z3153 127),(R Z7097 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4733 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1282 u90 90),Z5295,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2533 113),(R Z6352 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R (R Z7318 u88 88) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u1 Z415 1),Z4842,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5449,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R Z6730 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3718,Z7786,Z3718,Z3718⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4954 u76 76),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z2135,(R (R Z5769 u36 36) u100 100),Z2135,Z2135⟩,⟨Z3003,(R Z6923 u70 70),Z3003,Z3003⟩,Z4024⟩,⟨⟨(R u92 Z1005 92),Z5086,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2280,(R Z6024 u118 118),Z2280,Z2280⟩,⟨(R u94 Z3210 94),Z7158,(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4310⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4752,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1366 u28 28),Z5325,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2549 49),Z6440,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R Z7486 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u26 Z471 26),Z4885,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1815 u100 100),Z5491,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6761 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3767⟩,⟨⟨(R u79 Z747 79),(R Z4994 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2166,(R (R Z5786 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u127 Z3049 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4104 u76 76)⟩,⟨⟨Z1070,(R (R Z5151 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2340,(R Z6092 u70 70),Z2340,Z2340⟩,⟨(R u127 Z3257 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4476 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R (R Z5156 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u110 Z2380 110),(R Z6104 u82 82),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 Z3266 63),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4760,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u92 Z1376 92),Z5348,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2594,(R (R Z6539 u98 98) u101 101),Z2594,Z2594⟩,⟨Z3551,(R Z7498 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u26 Z478 26),Z4894,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1893 u38 38),Z5504,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6769 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3799⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R Z5014 u36 36) u76 76) u100 100),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u110 Z2175 110),Z5821,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u127 Z3062 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4576 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,Z5202,Z1155,Z1155⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6177 u82 82) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,(R (R Z7254 u82 82) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z315 15),Z4784,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 Z1481 94),(R (R Z5381 u36 36) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2636 113),Z6600,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z7560 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z556 79),(R Z4916 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 Z2064 104),Z5649,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2921 49),(R Z6842 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩,⟨⟨Z917,(R Z5041 u76 76),Z917,Z917⟩,⟨Z2223,Z5857,Z2223,Z2223⟩,⟨(R u92 Z3113 92),(R Z7068 u88 88),(R u92 Z3113 92),(R u92 Z3113 92)⟩,Z4192⟩⟩,⟨⟨⟨Z88,Z4664,Z88,Z88⟩,⟨Z1195,Z5251,Z1195,Z1195⟩,⟨(R u49 Z2515 49),Z6244,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R Z7286 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z367,Z4811,Z367,Z367⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5417,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2688,Z6688,Z2688,Z2688⟩,⟨Z3683,(R (R Z7743 u98 98) u101 101),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z634 15),(R Z4940 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2109,Z5703,Z2109,Z2109⟩,⟨(R u26 Z2969 26),(R (R Z6901 u70 70) u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3883⟩,⟨⟨Z973,Z5061,Z973,Z973⟩,⟨Z2252,(R Z5964 u82 82),Z2252,Z2252⟩,⟨(R u127 Z3165 127),(R Z7105 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4275 u36 36) u100 100)⟩⟩,⟨⟨⟨Z158,(R Z4739 u76 76),Z158,Z158⟩,⟨(R u26 Z1296 26),Z5308,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2538 113),(R (R Z6372 u88 88) u101 101),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z7374 u101 101),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z437 65),Z4848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1782,(R (R Z5466 u36 36) u100 100),Z1782,Z1782⟩,⟨(R (R Z2750 u101 101) u118 118),(R Z6738 u98 98),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,⟨Z3735,Z7836,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z727 15),(R Z4962 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2144,(R (R Z5775 u36 36) u100 100),Z2144,Z2144⟩,⟨(R Z3014 u90 90),(R (R Z6946 u70 70) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4060 u76 76)⟩,⟨⟨Z1025,Z5095,Z1025,Z1025⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z6035 u70 70) u82 82),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3234 63),Z7166,(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z5183,Z1082,Z1082⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6120,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u63 Z3272 63),(R (R Z7210 u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z249,Z4765,Z249,Z249⟩,⟨(R u96 (R u92 Z1427 92) 96),Z5356,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u49 Z2598 49),(R Z6551 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3569,(R (R Z7528 u88 88) u98 98),Z3569,Z3569⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4899,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1989,Z5508,Z1989,Z1989⟩,⟨Z2855,(R Z6791 u118 118),Z2855,Z2855⟩,Z3816⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨Z3083,(R (R Z7039 u82 82) u88 88),Z3083,Z3083⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4583 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1174,Z5206,Z1174,Z1174⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6195 u82 82) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,(R Z7262 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z331 79),Z4792,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1492,Z5399,Z1492,Z1492⟩,⟨Z2656,(R Z6612 u101 101),Z2656,Z2656⟩,⟨Z3637,(R Z7592 u98 98),Z3637,Z3637⟩⟩,⟨⟨Z574,(R Z4920 u76 76),Z574,Z574⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5666 u36 36) u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2940 113),Z6855,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨Z941,(R Z5046 u76 76),Z941,Z941⟩,⟨Z2235,Z5869,Z2235,Z2235⟩,⟨(R u63 Z3125 63),(R (R Z7085 u88 88) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1206 u32 32),(R (R Z5272 u36 36) u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u113 Z2526 113),Z6272,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z7304,Z3452,Z3452⟩⟩,⟨⟨(R Z378 u40 40),Z4831,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5438,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u100 100),(R Z6713 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3697,(R (R Z7757 u98 98) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z659 79),(R Z4946 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2115,(R (R Z5761 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u26 Z2981 26),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z3976 u76 76)⟩,⟨⟨Z980,Z5070,Z980,Z980⟩,⟨Z2261,Z5980,Z2261,Z2261⟩,⟨Z3182,(R Z7132 u98 98),Z3182,Z3182⟩,Z4292⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4745 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5312,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u49 Z2542 49),(R (R Z6393 u88 88) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,Z7396,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4863 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1788 u36 36),(R (R Z5470 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2774 u38 38),Z6747,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3759⟩,⟨⟨(R u15 Z731 15),(R Z4979 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2151,(R (R Z5779 u36 36) u100 100),Z2151,Z2151⟩,⟨Z3018,(R (R (R Z6957 u70 70) u88 88) u118 118),Z3018,Z3018⟩,(R Z4076 u76 76)⟩,⟨⟨Z1052,Z5100,Z1052,Z1052⟩,⟨Z2315,(R (R Z6063 u70 70) u98 98),Z2315,Z2315⟩,⟨(R u63 Z3239 63),(R Z7175 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4560 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,Z5190,Z1089,Z1089⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6140 u101 101),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3321,(R (R Z7217 u82 82) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z270 u38 38),Z4769,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R (R Z6564 u98 98) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,(R (R Z7537 u88 88) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R Z510 u90 90),Z4903,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z2002 u40 40),(R (R Z5612 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2872,(R Z6801 u88 88),Z2872,Z2872⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5030 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2198,Z5842,Z2198,Z2198⟩,⟨(R Z3094 u28 28),(R Z7048 u82 82),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4588 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5218,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R Z6204 u82 82) u101 101),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨Z3395,(R (R Z7269 u82 82) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z343 79),Z4796,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5404,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2668 u36 36),(R Z6628 u101 101),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3647,Z7604,Z3647,Z3647⟩⟩,⟨⟨(R Z588 u28 28),(R Z4930 u76 76),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2083,(R (R Z5670 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6877,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩,⟨⟨Z961,(R Z5051 u76 76),Z961,Z961⟩,⟨Z2240,Z5874,Z2240,Z2240⟩,⟨(R u63 Z3140 63),(R Z7092 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1236 26),(R (R Z5276 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2530 113),Z6292,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7314 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z406,Z4836,Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5442,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R (R Z6721 u70 70) u98 98),Z2700,Z2700⟩,⟨Z3710,(R (R Z7766 u98 98) u118 118),Z3710,Z3710⟩⟩,⟨⟨(R Z692 u30 30),(R Z4950 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2131,(R (R Z5766 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2994,(R (R Z6914 u70 70) u82 82),Z2994,Z2994⟩,Z3988⟩,⟨⟨Z989,Z5081,Z989,Z989⟩,⟨Z2269,Z6008,Z2269,Z2269⟩,⟨(R (R Z3201 u30 30) u46 46),Z7140,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩,Z4304⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4749 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1362 u28 28),Z5320,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2546 49),Z6416,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3506,(R Z7459 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z455,(R (R Z4867 u36 36) u100 100),Z455,Z455⟩,⟨(R Z1812 u100 100),Z5484,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2779 u38 38),(R (R Z6754 u82 82) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3763⟩,⟨⟨(R u15 Z736 15),(R Z4989 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z2162 u46 46),(R (R Z5783 u36 36) u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 Z3037 63),(R (R Z6996 u70 70) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4096 u76 76)⟩,⟨⟨Z1059,(R (R Z5128 u36 36) u100 100),Z1059,Z1059⟩,⟨(R u110 Z2327 110),(R Z6080 u70 70),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3247 63),(R Z7185 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4565 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z5196,Z1129,Z1129⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6164 u118 118),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3328,(R (R Z7225 u82 82) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z300,Z4780,Z300,Z300⟩,⟨(R Z1471 u30 30),(R (R Z5377 u36 36) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2632 113),(R Z6572 u101 101),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,(R (R Z7555 u88 88) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z519 15),(R Z4908 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2029 u101 101),(R (R Z5616 u36 36) u100 100),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2884 u40 40),(R Z6808 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5037 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2214,Z5850,Z2214,Z2214⟩,⟨(R u92 Z3101 92),(R Z7054 u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4640,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1188,(R (R Z5237 u36 36) u100 100),Z1188,Z1188⟩,⟨(R Z2479 u40 40),(R (R Z6228 u82 82) u118 118),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3432,(R (R Z7281 u82 82) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z356,(R (R Z4803 u36 36) u100 100),Z356,Z356⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5413,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2678,Z6672,Z2678,Z2678⟩,⟨Z3666,Z7626,Z3666,Z3666⟩⟩,⟨⟨Z618,(R Z4935 u76 76),Z618,Z618⟩,⟨Z2104,Z5692,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R (R Z6887 u70 70) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩,⟨⟨Z967,(R Z5055 u76 76),Z967,Z967⟩,⟨Z2245,Z5934,Z2245,Z2245⟩,⟨(R u127 Z3154 127),Z7098,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4734 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1283 u90 90),Z5296,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z6363 u88 88) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3464,(R Z7319 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u1 Z423 1),Z4844,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5450,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2713 49),(R Z6731 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3719,Z7790,Z3719,Z3719⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z2136,(R (R Z5770 u36 36) u100 100),Z2136,Z2136⟩,⟨Z3005,(R Z6929 u70 70),Z3005,Z3005⟩,Z4032⟩,⟨⟨Z1006,Z5087,Z1006,Z1006⟩,⟨(R Z2289 u100 100),Z6025,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u110 (R u94 Z3213 94) 110),(R Z7161 u118 118),(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩,Z4312⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4753,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u92 Z1369 92),Z5326,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2550 49),(R Z6444 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R Z7488 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z472,Z4887,Z472,Z472⟩,⟨Z1817,Z5492,Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R (R Z6762 u82 82) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨(R u79 Z748 79),(R Z4998 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 Z2168 110),(R (R Z5787 u36 36) u100 100),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 Z3050 127),(R Z7022 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4108 u76 76)⟩,⟨⟨Z1071,(R (R Z5152 u36 36) u100 100),Z1071,Z1071⟩,⟨(R Z2347 u101 101),(R (R Z6095 u70 70) u118 118),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u127 Z3258 127),(R Z7197 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26347 ok26347)
