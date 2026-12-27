import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s20852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449560) (lf 57349) (lf 57349)) (node (lf 128105521160359) (lf 134148204101727) (lf 128105521160359) (lf 128105521160359)) (lf 66526963769429) (lf 3211559)) (node (node (lf 1138699) (lf 12214501430) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503480342) (lf 828753600833699860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101305041) (lf 3490135)) (node (node (lf 14161436819) (lf 1008923970718318676) (lf 14161436819) (lf 14161436819)) (node (lf 11953940565910645915652) (lf 8560280133385698639910) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315742763) (lf 107214597963800)) (node (node (lf 8117414157133615939732) (lf 882798991828877354) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027448465) (lf 7674737355146901635140) (lf 14027448465) (lf 14027448465)) (lf 8389615675) (lf 1008919579315667022))) (node (node (node (lf 1597579) (lf 102265050841116) (lf 1597579) (lf 1597579)) (node (lf 1548459) (lf 7674593206973476683784) (lf 1548459) (lf 1548459)) (lf 67626206978131) (lf 3424567)) (node (node (lf 9731940491) (lf 117660629778496) (lf 9731940491) (lf 9731940491)) (node (lf 94905178124558541550665770) (lf 972878684514615316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1925349) (lf 3440993)) (node (node (lf 3691192343) (lf 891787499385962504) (lf 3691192343) (lf 3691192343)) (node (lf 12175328519692063694914) (lf 1098979476094484530) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 62129722695761) (lf 981891931620196380)) (node (node (lf 1269903) (lf 12348915807) (lf 1269903) (lf 1269903)) (node (lf 133605092909203) (lf 7969903275824812474438) (lf 133605092909203) (lf 133605092909203)) (lf 1007735) (lf 1117024662070427760))) (node (node (node (lf 13221601413) (lf 783718699776720936) (lf 13221601413) (lf 13221601413)) (node (lf 7583834159) (lf 8560136001704948105224) (lf 7583834159) (lf 7583834159)) (lf 51133398294557) (lf 3195205)) (node (node (lf 11745222791) (lf 136353267253326) (lf 11745222791) (lf 11745222791)) (node (lf 8389140541) (lf 7748515297854340235284) (lf 8389140541) (lf 8389140541)) (lf 7852564549) (lf 3457393)) (node (node (lf 1946378251) (lf 909804096918732812) (lf 1946378251) (lf 1946378251)) (node (lf 14027366541) (lf 936856486981271620) (lf 14027366541) (lf 14027366541)) (lf 68727597867093) (lf 13087719478)) (node (node (lf 12953329809) (lf 909835982755938374) (lf 12953329809) (lf 12953329809)) (node (lf 51133264076869) (lf 9003056061838852423768) (lf 51133264076869) (lf 51133264076869)) (lf 3162371) (lf 9664364560))) (node (node (node (lf 13356032135) (lf 8855446054063609479208) (lf 13356032135) (lf 13356032135)) (node (lf 133053390700723) (lf 828743704692031500) (lf 133053390700723) (lf 133053390700723)) (lf 139103053766813) (lf 3342667)) (node (node (lf 936836693155233932) (lf 136354475212896) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953559225) (lf 1098959680724369428) (lf 12953559225) (lf 12953559225)) (lf 108807751488355205487820840) (lf 3539325)) (node (node (lf 51131384569877) (lf 891794096455729172) (lf 51131384569877) (lf 51131384569877)) (node (lf 114363102478534) (lf 127555697737832) (lf 114363102478534) (lf 114363102478534)) (lf 2039929) (lf 1116999922454822970)) (node (node (lf 100617059360903) (lf 1044949469739343952) (lf 100617059360903) (lf 100617059360903)) (lf 103367511432038939215151126) (lf 3178773) (lf 1080956277062172696)))) (node (node (node (node (lf 90119) (lf 1008923970718318616) (lf 90119) (lf 90119)) (node (lf 15637749897) (lf 7969624018563054534664) (lf 15637749897) (lf 15637749897)) (lf 12691900407449987498068) (lf 3195179)) (node (node (lf 5033271307) (lf 136351656640566) (lf 5033271307) (lf 5033271307)) (node (lf 100617260679318) (lf 828755799856988180) (lf 100617260679318) (lf 100617260679318)) (lf 1013430876934635680) (lf 3277145)) (node (node (lf 46731190542357) (lf 9150566962934502342742) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027664488512300269574) (lf 9002812842170206535722) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 68727060930661) (lf 13086916632)) (node (node (lf 270359) (lf 972870984376451114) (lf 270359) (lf 270359)) (node (lf 16174948497) (lf 9002920942854914785348) (lf 16174948497) (lf 16174948497)) (lf 68727329366077) (lf 119859854393428))) (node (node (node (lf 872488965) (lf 8855301932278463594524) (lf 872488965) (lf 872488965)) (node (lf 12617859212) (lf 8560036922513145774088) (lf 12617859212) (lf 12617859212)) (lf 121510733439131) (lf 3391803)) (node (node (lf 10537279629) (lf 136352327729216) (lf 10537279629) (lf 10537279629)) (node (lf 103366643826858) (lf 1098979474081218580) (lf 103366643826858) (lf 103366643826858)) (lf 1990887) (lf 3539297)) (node (node (lf 14429642899) (lf 972852292678778888) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233317385788735498) (lf 7969876243231931924530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13577312605488510992464) (lf 1135014318951071772)) (node (node (lf 2214830097) (lf 936852082962071612) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970752647314) (lf 9002983994349209714758) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 14093861976347205419070) (lf 1008885487810838544))) (node (node (node (lf 1105927) (lf 113260972589096) (lf 1105927) (lf 1105927)) (node (lf 7583637521) (lf 7969885227341442498568) (lf 7583637521) (lf 7583637521)) (lf 68725987057693) (lf 3342661)) (node (node (lf 1140973577) (lf 15033172052) (lf 1140973577) (lf 1140973577)) (node (lf 12685107357) (lf 9002902902068126203924) (lf 12685107357) (lf 12685107357)) (lf 16443547845) (lf 3375481)) (node (node (lf 85232590957988797898440714) (lf 990868890211549196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 990906280788394124) (lf 1098986073566904388) (lf 990906280788394124) (lf 990906280788394124)) (lf 112434676557187077582389332) (lf 981891933365026870)) (node (node (lf 417827) (lf 108858899685446) (lf 417827) (lf 417827)) (lf 48933972254741) (lf 3252619) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 864786791604420654) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094058517) (lf 7969759128750899150860) (lf 4094058517) (lf 4094058517)) (lf 1135030266232520860) (lf 3211601)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (node (lf 581699) (lf 1044936279760633894) (lf 581699) (lf 581699)) (lf 132506789404841) (lf 3539327)) (node (node (lf 85837127663781805736280084) (lf 990873288258060308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113813011087502) (lf 7969885255928744820796) (lf 113813011087502) (lf 113813011087502)) (lf 1693419988130267224) (lf 13087801408)) (node (node (lf 1035923583082487942) (lf 990907373118521426) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 118761685926086) (lf 3244315) (lf 12214255640)))) (node (node (node (node (lf 1106053) (lf 7084306414808068325404) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 6936642379230459625480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 136354476007638) (lf 3211569)) (node (node (lf 13624254603) (lf 12482936890) (lf 13624254603) (lf 13624254603)) (node (lf 136902151184553) (lf 7674647256766074994708) (lf 136902151184553) (lf 136902151184553)) (lf 876647) (lf 3490139)) (node (node (lf 83418980732527781374738436) (lf 8855446081551400173658) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 127008023109831) (lf 7969840210036866383914) (lf 127008023109831) (lf 127008023109831)) (lf 1639378441600868458) (lf 138551552344088)) (node (node (lf 778267) (lf 936846585403932722) (lf 778267) (lf 778267)) (node (lf 47834460741651) (lf 9002947964452679057476) (lf 47834460741651) (lf 47834460741651)) (lf 14020088513050675216444) (lf 138551552344148))) (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (node (lf 96218677297294) (lf 8560054936911655288840) (lf 96218677297294) (lf 96218677297294)) (lf 120960977617050) (lf 3350935)) (node (node (lf 3154255887) (lf 1008911876090396736) (lf 3154255887) (lf 3154255887)) (node (lf 1548349) (lf 7674692292762348781588) (lf 1548349) (lf 1548349)) (lf 1990851) (lf 3309929)) (node (node (lf 48929945346057) (lf 1098953083654496264) (lf 48929945346057) (lf 48929945346057)) (node (lf 8634058124478159274122) (lf 9003056040948131495986) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7852679251) (lf 878301994572759086)) (node (node (lf 4362346521) (lf 909834883244310596) (lf 4362346521) (lf 4362346521)) (node (lf 64327403610195) (lf 972888577434910794) (lf 64327403610195) (lf 64327403610195)) (lf 2072769) (lf 6420223621556246741008))) (node (node (node (lf 9597689991) (lf 131952670539816) (lf 9597689991) (lf 9597689991)) (node (lf 11216124835161132302352) (lf 8560235080896750436360) (lf 11216124835161132302352) (lf 11216124835161132302352)) (lf 12839492374438441861148) (lf 3260743)) (node (node (lf 5435957257) (lf 119861129461846) (lf 5435957257) (lf 5435957257)) (node (lf 16980091037) (lf 8117513229723985657876) (lf 16980091037) (lf 16980091037)) (lf 7047274567) (lf 3539321)) (node (node (lf 14698127515) (lf 747678908379611156) (lf 14698127515) (lf 14698127515)) (node (lf 1695823) (lf 1044949475108126800) (lf 1695823) (lf 1695823)) (lf 1135043461982863588) (lf 1135014320695902262)) (node (node (lf 1368103) (lf 972888576562495562) (lf 1368103) (lf 1368103)) (lf 64327672045589) (lf 3211529) (lf 9150666003643397701648))) (node (node (node (lf 92918464454791) (lf 131953073193006) (lf 92918464454791) (lf 92918464454791)) (node (lf 169328817618964) (lf 936849886958714892) (lf 169328817618964) (lf 169328817618964)) (lf 778319) (lf 3342673)) (node (node (lf 10134659219) (lf 1117005965339295822) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 8560172046994641551398) (lf 1630403) (lf 1630403)) (lf 1080992019110461608) (lf 878297594512916496)) (node (node (lf 121506572230805) (lf 882796792805621798) (lf 121506572230805) (lf 121506572230805)) (node (lf 62127843434513) (lf 936852083834486844) (lf 62127843434513) (lf 62127843434513)) (lf 136905641238713) (lf 14631329882)) (node (node (lf 2751782921) (lf 1044953867785855064) (lf 2751782921) (lf 2751782921)) (lf 118211594469526) (lf 3490077) (lf 1008911876090232856)))) (node (node (node (node (lf 1138823) (lf 7084333436405832597532) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 828753600028393480) (lf 15772016811) (lf 15772016811)) (lf 136354476007638) (lf 3375413)) (node (node (lf 1206973497100812292) (lf 138550948364346) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 136352328261800) (lf 891813891221798932) (lf 136352328261800) (lf 136352328261800)) (lf 942147) (lf 3277149)) (node (node (lf 10000416900) (lf 765686709819359240) (lf 10000416900) (lf 10000416900)) (node (lf 1035941177349128326) (lf 9003001993354556440618) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584211023) (lf 13087506460)) (node (node (lf 1319067) (lf 114361558098000) (lf 1319067) (lf 1319067)) (node (lf 102158438020455122562727954) (lf 8117540277710028996676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980549821) (lf 1135026965952036954))) (node (node (node (lf 1122437) (lf 8043708243428550230044) (lf 1122437) (lf 1122437)) (node (lf 4362461225) (lf 846777894142705672) (lf 4362461225) (lf 4362461225)) (lf 53332555817045) (lf 3506497)) (node (node (lf 9731956871) (lf 117661569302606) (lf 9731956871) (lf 9731956871)) (node (lf 4094124061) (lf 8560136008302017871892) (lf 4094124061) (lf 4094124061)) (lf 7852597349) (lf 3244397)) (node (node (lf 10330573015638421454868) (lf 101164465774604) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14832722117) (lf 972880885953790012) (lf 14832722117) (lf 14832722117)) (lf 16443662515) (lf 981891932828155950)) (node (node (lf 6510092321) (lf 990899676537126980) (lf 6510092321) (lf 6510092321)) (node (lf 51132995624981) (lf 9002984000946279481426) (lf 51132995624981) (lf 51132995624981)) (lf 1974497) (lf 8855256889685120040976))) (node (node (node (lf 11208351879) (lf 1080956277062533160) (lf 11208351879) (lf 11208351879)) (node (lf 92487031319406406267060242) (lf 8560280116893024223240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 139103322218715) (lf 3195211)) (node (node (lf 114909770817677) (lf 131956025983066) (lf 114909770817677) (lf 114909770817677)) (node (lf 516151) (lf 972858890620960788) (lf 516151) (lf 516151)) (lf 15638257831) (lf 3391869)) (node (node (lf 14698373275) (lf 101165002645524) (lf 14698373275) (lf 14698373275)) (node (lf 100949364644899552838074382) (lf 990910677626093656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 138555110105316) (lf 963877535123947578)) (node (node (lf 100617059377319) (lf 1098989367538212938) (lf 100617059377319) (lf 100617059377319)) (lf 1761367) (lf 3178765) (lf 1080949679992307736))) (node (node (node (lf 756683911430455428) (lf 1080959575597416494) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1499191) (lf 7674728317161321299980) (lf 1499191) (lf 1499191)) (lf 12986944728738600517664) (lf 3277139)) (node (node (lf 12013723795) (lf 9298167932724164952142) (lf 12013723795) (lf 12013723795)) (node (lf 1459221260487139394) (lf 8560235097389424853030) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1925227) (lf 981891930814890000)) (node (node (lf 121506572181645) (lf 972868785353195558) (lf 121506572181645) (lf 121506572181645)) (node (lf 1513271052884099088) (lf 972880880853516348) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16711884985) (lf 16913031292)) (node (node (lf 12416524455) (lf 120953527591004) (lf 12416524455) (lf 12416524455)) (lf 48934106603545) (lf 3440927) (lf 14362001432))))) (node (node (node (node (node (lf 90117) (lf 1008919572671741976) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 5460866824533992112136) (lf 128104447402121) (lf 128104447402121)) (lf 53332287332377) (lf 3227943)) (node (node (lf 1006739467) (lf 117659958689846) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957927) (lf 6936723450620822208532) (lf 101717107957927) (lf 101717107957927)) (lf 123709890896033) (lf 3178841)) (node (node (lf 7748434236364146507923) (lf 1080987063388209236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125357547602052) (lf 1044926380263669798) (lf 125357547602052) (lf 125357547602052)) (lf 7181262891) (lf 107214866432024)) (node (node (lf 8117414157133615939724) (lf 909820589593149482) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 123709085573265) (lf 9002902928456405270596) (lf 123709085573265) (lf 123709085573265)) (lf 8255135803) (lf 1080977173353726030))) (node (node (node (lf 1597587) (lf 9297996768450533867548) (lf 1597587) (lf 1597587)) (node (lf 1400973) (lf 7748380183268449107976) (lf 1400973) (lf 1400973)) (lf 104576584825608357357961242) (lf 3506487)) (node (node (lf 86321394720901) (lf 119859653066816) (lf 86321394720901) (lf 86321394720901)) (node (lf 94905178124558541550665754) (lf 990893083024130068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990885) (lf 3473761)) (node (node (lf 5838675991) (lf 909801897895477256) (lf 5838675991) (lf 5838675991)) (node (lf 12175256455500754599946) (lf 7674692309255023198258) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7584194665) (lf 1008913529384468508)) (node (node (lf 1237135) (lf 134152767570015) (lf 1237135) (lf 1237135)) (node (lf 1089990970954113218) (lf 9002956972751445442630) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1007711) (lf 1135039060579942512))) (node (node (node (lf 1220741) (lf 102265856147496) (lf 1220741) (lf 1220741)) (node (lf 7583686673) (lf 7674728314962298044424) (lf 7583686673) (lf 7583686673)) (lf 68725718605853) (lf 3227973)) (node (node (lf 13892968591) (lf 138552290541646) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311901) (lf 7969876226739257507860) (lf 68723839311901) (lf 68723839311901)) (lf 16443580645) (lf 3482023)) (node (node (lf 3959660571) (lf 936825694683004940) (lf 3959660571) (lf 3959660571)) (node (lf 14832771213) (lf 945863686236028996) (lf 14832771213) (lf 14832771213)) (lf 8389599349) (lf 927848737836482614)) (node (node (lf 15100813457) (lf 936857580520210502) (lf 15100813457) (lf 15100813457)) (node (lf 64327672078421) (lf 1098997064119713880) (lf 64327672078421) (lf 64327672078421)) (lf 3187075) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 9298275998224501112872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133053122240658) (lf 6936642381429482881036) (lf 133053122240658) (lf 133053122240658)) (lf 16980386013) (lf 3359055)) (node (node (lf 936836693155233928) (lf 138553498501216) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115490054304) (lf 8560054953404329705510) (lf 106115490054304) (lf 106115490054304)) (lf 13282160193960349040680) (lf 3359103)) (node (node (lf 51131384569869) (lf 909808494965243924) (lf 51131384569869) (lf 51131384569869)) (node (lf 936862535504150670) (lf 7674728343549600366652) (lf 936862535504150670) (lf 936862535504150670)) (lf 66528306077785) (lf 1135014320964337722)) (node (node (lf 127005875364007) (lf 114356457824336) (lf 127005875364007) (lf 127005875364007)) (lf 103367511432038939215052822) (lf 3408153) (lf 864786790262095896)))) (node (node (node (node (lf 155655) (lf 1117010363385823256) (lf 155655) (lf 155655)) (node (lf 128105521160329) (lf 8559919828922833928200) (lf 128105521160329) (lf 128105521160329)) (lf 12691792317210438565912) (lf 3309867)) (node (node (lf 5033385995) (lf 138550679928886) (lf 5033385995) (lf 5033385995)) (node (lf 106115288719529) (lf 6936741465019331723284) (lf 106115288719529) (lf 106115288719529)) (lf 843877) (lf 3342681)) (node (node (lf 1677893637) (lf 9298140915524447191126) (lf 1677893637) (lf 1677893637)) (node (lf 12027736546106338197510) (lf 909828291207708714) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13429788193594314408036) (lf 117660831105048)) (node (node (lf 778273) (lf 93465736896554) (lf 778273) (lf 778273)) (node (lf 1080987069898670224) (lf 7969930296323065118788) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 68727329235005) (lf 123158389325908))) (node (node (node (lf 1409359877) (lf 113260167282716) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 747672312182259720) (lf 1433647) (lf 1433647)) (lf 120410684874907) (lf 3440955)) (node (node (lf 1187981) (lf 138551351017536) (lf 1187981) (lf 1187981)) (node (lf 103366643826842) (lf 7231970434992514236436) (lf 103366643826842) (lf 103366643826842)) (lf 1892547) (lf 3162467)) (node (node (lf 12282159239) (lf 990866691188293640) (lf 12282159239) (lf 12282159239)) (node (lf 14698537163) (lf 9002893911361545863218) (lf 14698537163) (lf 14698537163)) (lf 16175145169) (lf 878304193193394216)) (node (node (lf 4362346525) (lf 972880879981101116) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 8117513259410799607882) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072825) (lf 1080943082922508304))) (node (node (node (lf 2617319431) (lf 11274977320) (lf 2617319431) (lf 2617319431)) (node (lf 7583834129) (lf 7969903241739952013320) (lf 7583834129) (lf 7583834129)) (lf 68725718556701) (lf 3162439)) (node (node (lf 1140957193) (lf 16107044948) (lf 1140957193) (lf 1140957193)) (node (lf 16980091067) (lf 9002920916466635718676) (lf 16980091067) (lf 16980091067)) (lf 2007269) (lf 3424633)) (node (node (lf 10537361555) (lf 1044912086343999500) (lf 10537361555) (lf 10537361555)) (node (lf 114362766885004) (lf 972886383511928902) (lf 114362766885004) (lf 114362766885004)) (lf 139104933028083) (lf 1008913531129298998)) (node (node (lf 1384581) (lf 1098987168514957382) (lf 1384581) (lf 1384581)) (lf 64327403610133) (lf 3285391) (lf 136349106503696))) (node (node (node (lf 9739988966106397196292) (lf 8855301942174068244526) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7852236851) (lf 828760197366693900) (lf 7852236851) (lf 7852236851)) (lf 794719) (lf 3244369)) (node (node (lf 5570207763) (lf 981897974504915022) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 101166210711590) (lf 614467) (lf 614467)) (lf 132506789388457) (lf 1597475)) (node (node (lf 85837127663781805736280076) (lf 1044916484390510612) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1712209) (lf 7969903270327254335548) (lf 1712209) (lf 1712209)) (lf 16712114393) (lf 13826023502)) (node (node (lf 1035927981128999046) (lf 1044950569250971730) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 972895731106496662) (lf 3375389) (lf 12482723864)))) (node (node (node (node (lf 1138821) (lf 92369446043676) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 8559955857719852957704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 15034163414) (lf 3244337)) (node (node (lf 13624369291) (lf 123157785346106) (lf 13624369291) (lf 13624369291)) (node (lf 105565532897448) (lf 9002812830075578630164) (lf 105565532897448) (lf 105565532897448)) (lf 942183) (lf 3178845)) (node (node (lf 85771907383428) (lf 630578720997998600) (lf 85771907383428) (lf 85771907383428)) (node (lf 118211393151111) (lf 7674728333653995716650) (lf 118211393151111) (lf 118211393151111)) (lf 1639378441399517284) (lf 878297595318222876)) (node (node (lf 188431) (lf 990889780932476978) (lf 188431) (lf 188431)) (node (lf 102158438020456222141603906) (lf 7969939303522319876164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 14020088513050138345532) (lf 981902379597906006))) (node (node (node (lf 4630683653) (lf 131951865233436) (lf 4630683653) (lf 4630683653)) (node (lf 11745444006) (lf 828760197098258440) (lf 11745444006) (lf 11745444006)) (lf 120960977551514) (lf 3375425)) (node (node (lf 5301739535) (lf 1080969471202066496) (lf 5301739535) (lf 5301739535)) (node (lf 4362575931) (lf 7748479269057321205780) (lf 4362575931) (lf 4362575931)) (lf 1089999768121016514) (lf 3342697)) (node (node (lf 48929945329673) (lf 666609717040283660) (lf 48929945329673) (lf 48929945329673)) (node (lf 14027415749) (lf 1098976173398786098) (lf 14027415749) (lf 14027415749)) (lf 7852679219) (lf 13087653934)) (node (node (lf 6509830169) (lf 936856481008582724) (lf 6509830169) (lf 6509830169)) (node (lf 48933972369429) (lf 9003002010946742485066) (lf 48933972369429) (lf 48933972369429)) (lf 2040049) (lf 92368640737296))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667081232) (lf 8560262102494514708488) (lf 1369155863667081232) (lf 1369155863667081232)) (lf 12839492372788973043740) (lf 3293511)) (node (node (lf 114908697059469) (lf 123159664394326) (lf 114908697059469) (lf 114908697059469)) (node (lf 1135012671898730652) (lf 9002956945263654748180) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7047274535) (lf 3187075)) (node (node (lf 12550627475) (lf 765693306889125908) (lf 12550627475) (lf 12550627475)) (node (lf 44535523139655) (lf 114361558204496) (lf 44535523139655) (lf 44535523139655)) (lf 138555110105330) (lf 13087752250)) (node (node (lf 88859811084653856798556166) (lf 990902975072010314) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 64327135043605) (lf 3227913) (lf 756690501989793816))) (node (node (node (lf 92918464454789) (lf 136351119769646) (lf 92918464454789) (lf 92918464454789)) (node (lf 169332575797298) (lf 972878683977744396) (lf 169332575797298) (lf 169332575797298)) (lf 1843297) (lf 3162451)) (node (node (lf 10403094675) (lf 8265105228598277226574) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 7969885243834116915238) (lf 1663171) (lf 1663171)) (lf 1117020816129425576) (lf 878304191582781456)) (node (node (lf 88521223348365) (lf 909818390569893926) (lf 88521223348365) (lf 88521223348365)) (node (lf 62128917192721) (lf 9002947960054632546364) (lf 62128917192721) (lf 62128917192721)) (lf 136905641107641) (lf 15033983072)) (node (node (lf 7046766631) (lf 118754504335448) (lf 7046766631) (lf 7046766631)) (lf 1777753) (lf 3522845) (lf 1080969471201902616)))) (node (node (node (node (lf 1204359) (lf 95667980976156) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 6936723444023752441864) (lf 12550758539) (lf 12550758539)) (lf 16644833497) (lf 3424565)) (node (node (lf 1206980094371930122) (lf 9150566947541339553850) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1531963) (lf 909828289731313684) (lf 1531963) (lf 1531963)) (lf 942115) (lf 3318163)) (node (node (lf 85771907383428) (lf 101164197339144) (lf 85771907383428) (lf 85771907383428)) (node (lf 1035945575395639430) (lf 891813893235064882) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584210991) (lf 927848736091652124)) (node (node (lf 1319063) (lf 118759604551743) (lf 1319063) (lf 1319063)) (node (lf 102158438020456222074355730) (lf 9002983993249698086980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16980353213) (lf 1080987068958376032))) (node (node (node (lf 13221568645) (lf 1080949679992766492) (lf 13221568645) (lf 13221568645)) (node (lf 3154452497) (lf 972878683709308936) (lf 3154452497) (lf 3154452497)) (lf 68725987057755) (lf 3522881)) (node (node (lf 11745239183) (lf 119860592590926) (lf 11745239183) (lf 11745239183)) (node (lf 8389107771) (lf 846758101054357524) (lf 8389107771) (lf 8389107771)) (lf 7047258181) (lf 3309933)) (node (node (lf 10330573011789929414664) (lf 846753702135431180) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624713357) (lf 990895284463304764) (lf 13624713357) (lf 13624713357)) (lf 16309182643) (lf 1080971124630487086)) (node (node (lf 10805813393) (lf 1044942872669577284) (lf 10805813393) (lf 10805813393)) (node (lf 64327135158341) (lf 9003002015344788996178) (lf 64327135158341) (lf 64327135158341)) (lf 1974465) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 1116985074618368040) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 9003001974662858768392) (lf 102816619585683) (lf 102816619585683)) (lf 123709890977949) (lf 3244363)) (node (node (lf 114909770817673) (lf 136354072559706) (lf 114909770817673) (lf 114909770817673)) (node (lf 516143) (lf 9002983966861419020308) (lf 516143) (lf 516143)) (lf 15503777959) (lf 3416479)) (node (node (lf 1286173) (lf 846758098034458644) (lf 1286173) (lf 1286173)) (node (lf 114912858300615) (lf 1044953873154637912) (lf 114912858300615) (lf 114912858300615)) (lf 8121147479) (lf 981891933633462330)) (node (node (lf 96218610196615) (lf 945870277333106768) (lf 96218610196615) (lf 96218610196615)) (lf 48934106587207) (lf 3244301) (lf 783718697226534936))) (node (node (node (lf 92368171745412) (lf 1135002771931168814) (lf 92368171745412) (lf 92368171745412)) (node (lf 11437260579116744491030) (lf 7969885229540465754124) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 12986944728738600452128) (lf 3391829)) (node (node (lf 14161207443) (lf 9150666037728258162766) (lf 14161207443) (lf 14161207443)) (node (lf 1459212463387459588) (lf 8560262118987189125158) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7449976939) (lf 1080971122617221136)) (node (node (lf 121508719730837) (lf 1044926379995160614) (lf 121508719730837) (lf 121508719730837)) (node (lf 1513271053890756624) (lf 9002983988851651575868) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 136904835801273) (lf 113262784577614)) (node (node (lf 11342766217) (lf 1098999263142862940) (lf 11342766217) (lf 11342766217)) (lf 66526963769431) (lf 3490079) (lf 15033171992))))) (node (node (node (node (node (lf 155653) (lf 1080977167783411736) (lf 155653) (lf 155653)) (node (lf 12416524425) (lf 6124949611188743929864) (lf 12416524425) (lf 12416524425)) (lf 66526426865689) (lf 3309863)) (node (node (lf 1812045835) (lf 123157516910646) (lf 1812045835) (lf 1812045835)) (node (lf 101167352135830) (lf 8560036929110215540756) (lf 101167352135830) (lf 101167352135830)) (lf 15101272273) (lf 3211609)) (node (node (lf 1220629) (lf 1117015860944044116) (lf 1220629) (lf 1220629)) (node (lf 47834057990151) (lf 9003056034351061729318) (lf 47834057990151) (lf 47834057990151)) (lf 15772246187) (lf 1597464)) (node (node (lf 8117414155484147122316) (lf 936842187357421610) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16175079633) (lf 7969903274725300846660) (lf 16175079633) (lf 16175079633)) (lf 2072701) (lf 1135020368882270286))) (node (node (node (lf 873778601320824964) (lf 105563585773596) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12684976269) (lf 7969741112153366380552) (lf 12684976269) (lf 12684976269)) (lf 104576584825608357357895706) (lf 3522871)) (node (node (lf 9731940485) (lf 123158187999296) (lf 9731940485) (lf 9731940485)) (node (lf 94905178124558541550600218) (lf 1044936278552674324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1876163) (lf 3490145)) (node (node (lf 5838921751) (lf 936823495659749384) (lf 5838921751) (lf 5838921751)) (node (lf 12175328513094792527882) (lf 9002857882564526833714) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7584194641) (lf 1080971123422527516)) (node (node (lf 87971266216078) (lf 882808887433527356) (lf 87971266216078) (lf 87971266216078)) (node (lf 981902380672499858) (lf 8560262136579375169606) (lf 981902380672499858) (lf 981902380672499858)) (lf 974959) (lf 1135043458626453624))) (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (node (lf 4362412049) (lf 8117450172732132589576) (lf 4362412049) (lf 4362412049)) (lf 68725987057749) (lf 3260741)) (node (node (lf 1187857) (lf 14362001492) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 8117450179329202356244) (lf 8389107741) (lf 8389107741)) (lf 15638241477) (lf 3277173)) (node (node (lf 6107144219) (lf 945832893937762316) (lf 6107144219) (lf 6107144219)) (node (lf 14832672909) (lf 972885284000301124) (lf 14832672909) (lf 14832672909)) (lf 8121131093) (lf 107214598209590)) (node (node (lf 319523) (lf 945864779774967878) (lf 319523) (lf 319523)) (lf 51133264076821) (lf 3219847) (lf 119856431841296))) (node (node (node (lf 1122313) (lf 100067235512366) (lf 1122313) (lf 1122313)) (node (lf 133053390676114) (lf 9002677717688710758412) (lf 133053390676114) (lf 133053390676114)) (lf 15101304989) (lf 3490127)) (node (node (lf 936836693155217544) (lf 136355548954736) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1597507) (lf 9002812839971183280166) (lf 1597507) (lf 1597507)) (lf 13282196222757368004648) (lf 3383707)) (node (node (lf 85835946946058649289785356) (lf 936830092729516052) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 114363102478478) (lf 7969876248729490063420) (lf 114363102478478) (lf 114363102478478)) (lf 1693419988264583256) (lf 12885426211)) (node (node (lf 819750800968704134) (lf 1098992666073096272) (lf 819750800968704134) (lf 819750800968704134)) (lf 119311441748167) (lf 3424537) (lf 11677319192)))) (node (node (node (node (lf 155659) (lf 1117015860944044056) (lf 155659) (lf 155659)) (node (lf 1044936279962468488) (lf 6124985639985762959368) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 12691900407449987498008) (lf 3359023)) (node (node (lf 5033517067) (lf 1008906378532257846) (lf 5033517067) (lf 5033517067)) (node (lf 136902151184567) (lf 9002776801278559600660) (lf 136902151184567) (lf 136902151184567)) (lf 876645) (lf 3359067)) (node (node (lf 5704458261) (lf 9150593984532266614870) (lf 5704458261) (lf 5704458261)) (node (lf 12027736550504384708614) (lf 936849888971980842) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13429788193594314408036) (lf 123158389325848)) (node (node (lf 221207) (lf 1098971775352168490) (lf 221207) (lf 221207)) (node (lf 1728595) (lf 8560226106682844512324) (lf 1728595) (lf 1728595)) (lf 68726792364093) (lf 131954482479188))) (node (node (node (lf 4630585349) (lf 10469670940) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 9002758780282980319240) (lf 3154468903) (lf 3154468903)) (lf 120960977617098) (lf 3506491)) (node (node (lf 1286285) (lf 8265069192104676802624) (lf 1286285) (lf 1286285)) (node (lf 103366643761306) (lf 7305757411287486660628) (lf 103366643761306) (lf 103366643761306)) (lf 1990891) (lf 3178857)) (node (node (lf 14429642887) (lf 1044909887320743944) (lf 14429642887) (lf 14429642887)) (node (lf 15772278987) (lf 9002947954557074407474) (lf 15772278987) (lf 15772278987)) (lf 16175136976) (lf 1008913530189774888)) (node (node (lf 6509830173) (lf 103361341546556) (lf 6509830173) (lf 6509830173)) (node (lf 51133264076883) (lf 9002956974950468698186) (lf 51133264076883) (lf 51133264076883)) (lf 2072817) (lf 85771570872336))) (node (node (node (lf 4764803079) (lf 119858042454056) (lf 4764803079) (lf 4764803079)) (node (lf 1369155863667130408) (lf 7969939270536971042824) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 12839492374438441861204) (lf 3211591)) (node (node (lf 44531361882121) (lf 16643981396) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953559197) (lf 9002947938064399990804) (lf 12953559197) (lf 12953559197)) (lf 1876165) (lf 3449251)) (node (node (lf 10537361547) (lf 76973062479884) (lf 10537361547) (lf 10537361547)) (node (lf 120959836651660) (lf 972888582535184458) (lf 120959836651660) (lf 120959836651660)) (lf 139104933028069) (lf 1080971125167358006)) (node (node (lf 1876137) (lf 936859779543466058) (lf 1876137) (lf 1876137)) (lf 64327672045637) (lf 3318163) (lf 138548129792016))) (node (node (node (lf 9740061023700435124228) (lf 11677630510) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852154901) (lf 9002812825677532119052) (lf 7852154901) (lf 7852154901)) (lf 778331) (lf 3260753)) (node (node (lf 5570256915) (lf 1008919572671791182) (lf 5570256915) (lf 5570256915)) (node (lf 680003) (lf 8560136018197622521894) (lf 680003) (lf 680003)) (lf 136905372803241) (lf 107212047581200)) (node (node (lf 85837127663781805736230924) (lf 81371108990996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 62128917192783) (lf 7969930291925018607676) (lf 62128917192783) (lf 62128917192783)) (lf 16712114361) (lf 1597524)) (node (node (lf 1035927981531652230) (lf 115455969452114) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 118761685926038) (lf 3391773) (lf 12885426200)))) (node (node (node (node (lf 1204357) (lf 756690504942682140) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 9002677715489687502856) (lf 12550791339) (lf 12550791339)) (lf 136354476007638) (lf 3326257)) (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (node (lf 136352328261814) (lf 846777894948012052) (lf 136352328261814) (lf 136352328261814)) (lf 942187) (lf 3195229)) (node (node (lf 85771907383428) (lf 666607518017028104) (lf 85771907383428) (lf 85771907383428)) (node (lf 1035945575865442498) (lf 972870985248866346) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1639378441600868452) (lf 878301993364799516)) (node (node (lf 778263) (lf 107764488331332) (lf 778263) (lf 778263)) (node (lf 102157552558725185994768402) (lf 8117513256112264724548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 14020088509751603462204) (lf 1008923977362178134))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (node (lf 11745443982) (lf 8560090965708674318344) (lf 11745443982) (lf 11745443982)) (lf 120410617757850) (lf 3408193)) (node (node (lf 5301985295) (lf 1135012667535818816) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026781) (lf 7969840197942238478356) (lf 35738222026781) (lf 35738222026781)) (lf 1876069) (lf 3178861)) (node (node (lf 10330320810210796666888) (lf 747674510333100044) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14832771275) (lf 882808893406216252) (lf 14832771275) (lf 14832771275)) (lf 7718199347) (lf 927848737299611694)) (node (node (lf 4362346513) (lf 945863680263340100) (lf 4362346513) (lf 4362346513)) (node (lf 51132995625029) (lf 9002956978249003581520) (lf 51132995625029) (lf 51132995625029)) (lf 2040033) (lf 95667175669776))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 972852293551194120) (lf 1466419) (lf 1466419)) (lf 12839492374438441811996) (lf 3342663)) (node (node (lf 114908697059465) (lf 131955757547606) (lf 114908697059465) (lf 114908697059465)) (node (lf 532543) (lf 8117540251321749930004) (lf 532543) (lf 532543)) (lf 6912794663) (lf 3219847)) (node (node (lf 14698111123) (lf 801722103908155412) (lf 14698111123) (lf 14698111123)) (node (lf 100949364644900102929465358) (lf 972892980581695570) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136355885498596) (lf 927848738104918074)) (node (node (lf 88859811120682653817520134) (lf 1044946171204460618) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 102762974726248130400632852) (lf 3293449) (lf 864776894657298456))) (node (node (node (lf 756683911430455428) (lf 138550143057966) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1387172460931465236) (lf 990893082487259148) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 12986944728738600517712) (lf 3195219)) (node (node (lf 12013707411) (lf 8265123242996786741326) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 8560199068592405823526) (lf 1728707) (lf 1728707)) (lf 1117024664621465768) (lf 13087408144)) (node (node (lf 121506840682645) (lf 936839988334166054) (lf 121506840682645) (lf 121506840682645)) (node (lf 1513271053890756686) (lf 8117540273311982485564) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16712016089) (lf 16107724912)) (node (node (lf 57727112241161) (lf 1098997064119607384) (lf 57727112241161) (lf 57727112241161)) (lf 53332287348821) (lf 3359007) (lf 13825064984)))) (node (node (node (node (lf 1597575) (lf 8855220867485170778140) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 7231871349203642138632) (lf 15772115115) (lf 15772115115)) (lf 1794139) (lf 3359031)) (node (node (lf 1206980094170578948) (lf 113262583201856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33539064487979) (lf 936849887495585812) (lf 33539064487979) (lf 33539064487979)) (lf 106994141370981130044981282) (lf 3375457)) (node (node (lf 10470203524) (lf 846751503112175624) (lf 10470203524) (lf 10470203524)) (node (lf 8486466157489704943750) (lf 936849889508851762) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449731119) (lf 107212853379100)) (node (node (lf 1319055) (lf 118759604609112) (lf 1319055) (lf 1319055)) (node (lf 133605361377491) (lf 9003002007648207601732) (lf 133605361377491) (lf 133605361377491)) (lf 139104664395965) (lf 1117015865977405536))) (node (node (node (lf 10000375941) (lf 1134992876326518812) (lf 10000375941) (lf 10000375941)) (node (lf 7583686697) (lf 1044936277747367944) (lf 7583686697) (lf 7583686697)) (lf 53332555816989) (lf 3547567)) (node (node (lf 13892722831) (lf 123159127523406) (lf 13892722831) (lf 13892722831)) (node (lf 68723570860061) (lf 9002857866071852417044) (lf 68723570860061) (lf 68723570860061)) (lf 7852630117) (lf 3342701)) (node (node (lf 10330573015638421454856) (lf 882782499154460684) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14832722061) (lf 1044938479991849020) (lf 14832722061) (lf 14832722061)) (lf 134156727763122) (lf 1135014320159031342)) (node (node (lf 12953329821) (lf 107759388057668) (lf 12953329821) (lf 12953329821)) (node (lf 46734814781461) (lf 9003002018643323879512) (lf 46734814781461) (lf 46734814781461)) (lf 1843393) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 1134999473396285480) (lf 11208417415) (lf 11208417415)) (node (lf 133603213631667) (lf 1044909887589253128) (lf 133603213631667) (lf 133603213631667)) (lf 16980353243) (lf 3260747)) (node (node (lf 720655664502898824) (lf 138553095848026) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1581121) (lf 9003001981259928535060) (lf 1581121) (lf 1581121)) (lf 1908841) (lf 3441021)) (node (node (lf 33537050976269) (lf 846758100181942292) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912858267791) (lf 118759604715608) (lf 114912858267791) (lf 114912858267791)) (lf 8121147447) (lf 1008913531397734458)) (node (node (lf 127005338443943) (lf 972891875097378896) (lf 127005338443943) (lf 127005338443943)) (lf 65426781003847) (lf 3293453) (lf 864783491727163416))) (node (node (node (lf 92368641532038) (lf 102266795671606) (lf 92368641532038) (lf 92368641532038)) (node (lf 11437512784544503578662) (lf 7969903243938975268876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12986944728738332016672) (lf 3424597)) (node (node (lf 12013756563) (lf 9298276019115222040654) (lf 12013756563) (lf 12013756563)) (node (lf 1459221259480481796) (lf 972868786225610790) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8255283307) (lf 1135014318145765392)) (node (node (lf 6936696433977169445004) (lf 91266713640998) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15101206735) (lf 9003002003250161090620) (lf 15101206735) (lf 15101206735)) (lf 1121530463204868280) (lf 963883583041880142)) (node (node (lf 15637749927) (lf 127550597431391) (lf 15637749927) (lf 15637749927)) (lf 53332287348761) (lf 3522847) (lf 16107044888))))) (node (node (node (node (node (lf 286725) (lf 123151745450008) (lf 286725) (lf 286725)) (node (lf 15637881001) (lf 6936606350433440595976) (lf 15637881001) (lf 15637881001)) (lf 66526963769369) (lf 3162411)) (node (node (lf 2885787659) (lf 131953610063926) (lf 2885787659) (lf 2885787659)) (node (lf 101167352037526) (lf 9002758786880050085908) (lf 101167352037526) (lf 101167352037526)) (lf 123709622460577) (lf 3227993)) (node (node (lf 1946361877) (lf 1135039055815114836) (lf 1946361877) (lf 1946361877)) (node (lf 12027736550504854511682) (lf 1098969576329019430) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 15772237994) (lf 113262784528408)) (node (node (lf 8117414157133615890572) (lf 945849386612178986) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15101206673) (lf 8117477227315245695044) (lf 15101206673) (lf 15101206673)) (lf 68727329366109) (lf 117660831105108))) (node (node (node (lf 1089541) (lf 864776895999770652) (lf 1089541) (lf 1089541)) (node (lf 1548429) (lf 8117315064743311228936) (lf 1548429) (lf 1548429)) (lf 121510733439179) (lf 3359035)) (node (node (lf 10537279629) (lf 131954281152576) (lf 10537279629) (lf 10537279629)) (node (lf 103916399648939) (lf 101165002752020) (lf 103916399648939) (lf 103916399648939)) (lf 1925351) (lf 3514795)) (node (node (lf 12282159251) (lf 945830694914506760) (lf 12282159251) (lf 12282159251)) (node (lf 12175328519691862294538) (lf 7674728338052042227762) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7584161873) (lf 1116999920441557020)) (node (node (lf 2214830105) (lf 891816086688284732) (lf 2214830105) (lf 2214830105)) (node (lf 1089988771729391762) (lf 972886378411655238) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 974943) (lf 9663873040))) (node (node (node (lf 1613957) (lf 864783493069537320) (lf 1613957) (lf 1613957)) (node (lf 7583834153) (lf 8560172030501967134728) (lf 7583834153) (lf 7583834153)) (lf 53332555767837) (lf 3293509)) (node (node (lf 1140973581) (lf 14630469716) (lf 1140973581) (lf 1140973581)) (node (lf 12953559227) (lf 9002893894868871446548) (lf 12953559227) (lf 12953559227)) (lf 1908965) (lf 3252619)) (node (node (lf 6107389979) (lf 972854491702034444) (lf 6107389979) (lf 6107389979)) (node (lf 120960239354052) (lf 990899682509815876) (lf 120960239354052) (lf 120960239354052)) (lf 8389566549) (lf 963877534855512118)) (node (node (lf 352291) (lf 990900776048754758) (lf 352291) (lf 352291)) (lf 64327403610181) (lf 3227907) (lf 123154966773776))) (node (node (node (lf 13745036271623) (lf 105564793733166) (lf 13745036271623) (lf 13745036271623)) (node (lf 1089973376620322962) (lf 8560036924712169029644) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16980353181) (lf 3178833)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 972878685722574886) (lf 565315) (lf 565315)) (lf 13282196226605860028456) (lf 3506559)) (node (node (lf 85837127537679366701088780) (lf 945837291984273428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 114363102445710) (lf 9002893916859104002108) (lf 114363102445710) (lf 114363102445710)) (lf 1693419988264484952) (lf 12885450816)) (node (node (lf 1035927981531660455) (lf 972892974609006674) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 118211661586583) (lf 3490073) (lf 1080959575597105176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6420223628153316507676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 828743704423596040) (lf 1400875) (lf 1400875)) (lf 136904298930391) (lf 3178801)) (node (node (lf 11476770955) (lf 105565599039546) (lf 11476770955) (lf 11476770955)) (node (lf 136901614297257) (lf 6936777493816350752788) (lf 136901614297257) (lf 136901614297257)) (lf 942181) (lf 3391835)) (node (node (lf 5704491029) (lf 9298167937122211463254) (lf 5704491029) (lf 5704491029)) (node (lf 98531217821735768159698950) (lf 972878685991010346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1639371844329750628) (lf 136352529055768)) (node (node (lf 221199) (lf 882803389875388466) (lf 221199) (lf 221199)) (node (lf 50033618231379) (lf 936856481880997956) (lf 50033618231379) (lf 50033618231379)) (lf 14020088513050675347516) (lf 136352529055828))) (node (node (node (lf 1409392645) (lf 119857237147676) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 7969759126551875895304) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 990912328639266970) (lf 3522875)) (node (node (lf 1171471) (lf 981890277923520576) (lf 1171471) (lf 1171471)) (node (lf 102816283967642) (lf 7453331363877431509012) (lf 102816283967642) (lf 102816283967642)) (lf 1925315) (lf 3211625)) (node (node (lf 14429905047) (lf 74774039224328) (lf 14429905047) (lf 14429905047)) (node (lf 129207314800843) (lf 9003001997752602951730) (lf 129207314800843) (lf 129207314800843)) (lf 1990771) (lf 1135014319756378152)) (node (node (lf 2214797329) (lf 891820484734795844) (lf 2214797329) (lf 2214797329)) (node (lf 48933972369477) (lf 8560262138778398425162) (lf 48933972369477) (lf 48933972369477)) (lf 2072801) (lf 9297861653864642740240))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (node (lf 1369155862459121680) (lf 8117513223126915891208) (lf 1369155862459121680) (lf 1369155862459121680)) (lf 12839366271999406669852) (lf 3227975)) (node (node (lf 5435957261) (lf 16912449620) (lf 5435957261) (lf 5435957261)) (node (lf 16980123837) (lf 7969939277134040809492) (lf 16980123837) (lf 16980123837)) (lf 1892455) (lf 3506553)) (node (node (lf 12550643867) (lf 1098955282677751820) (lf 12550643867) (lf 12550643867)) (node (lf 120960239304844) (lf 972891881070067792) (lf 120960239304844) (lf 120960239304844)) (lf 1135043461982863588) (lf 1116999922186387510)) (node (node (lf 15302197380) (lf 945866978798223434) (lf 15302197380) (lf 15302197380)) (lf 51132995510293) (lf 3178761) (lf 8855446040869469945872))) (node (node (node (lf 9740061028098481635332) (lf 123156980039726) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7852236821) (lf 846777894411141132) (lf 7852236821) (lf 7852236821)) (lf 778327) (lf 3293521)) (node (node (lf 5570453523) (lf 1080977167783460942) (lf 5570453523) (lf 5570453523)) (node (lf 1614019) (lf 7674728331454972461094) (lf 1614019) (lf 1614019)) (lf 1117024664621465828) (lf 878287698908119056)) (node (node (lf 86322065875085) (lf 1098959680724262932) (lf 86322065875085) (lf 86322065875085)) (node (lf 53331750412305) (lf 8560226102284798001212) (lf 53331750412305) (lf 53331750412305)) (lf 136905641238745) (lf 14362894422)) (node (node (lf 1384489) (lf 990910671653404760) (lf 1384489) (lf 1384489)) (lf 118761685827734) (lf 3440925) (lf 105558753935384)))) (node (node (node (node (lf 1597573) (lf 8855193845887406506012) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 6272640657369000624136) (lf 11745452171) (lf 11745452171)) (lf 16644776150) (lf 3162419)) (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (node (lf 136351858475176) (lf 882806691967041556) (lf 136351858475176) (lf 136351858475176)) (lf 876579) (lf 3244381)) (node (node (lf 10470203538) (lf 747672311309844488) (lf 10470203538) (lf 10470203538)) (node (lf 963883583311200390) (lf 9002983978956046925866) (lf 963883583311200390) (lf 963883583311200390)) (lf 7584211051) (lf 878304192388087836)) (node (node (lf 86441664369572614215221262) (lf 108863999959110) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438002440724053245970) (lf 9002956971651933814852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980549853) (lf 1008926176385433690))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (node (lf 11745411214) (lf 9002812823478508863496) (lf 11745411214) (lf 11745411214)) (lf 1810525) (lf 3440961)) (node (node (lf 9731956875) (lf 13825114190) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311931) (lf 8117414150532183326740) (lf 68723839311931) (lf 68723839311931)) (lf 7315726437) (lf 3195245)) (node (node (lf 84628054144109948558278664) (lf 801717705861644300) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 14027415693) (lf 936852088934760508) (lf 14027415693) (lf 14027415693)) (lf 16443662547) (lf 107214061338670)) (node (node (lf 6509830161) (lf 972885278027612228) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045651) (lf 8117540285406610391122) (lf 64327672045651) (lf 64327672045651)) (lf 2040001) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 1008898681950863400) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 9002983960264349253640) (lf 3959873587) (lf 3959873587)) (lf 15101305051) (lf 3162443)) (node (node (lf 114908697043081) (lf 123159932829786) (lf 114908697043081) (lf 114908697043081)) (node (lf 516155) (lf 8560262109091584475156) (lf 516155) (lf 516155)) (lf 15638257863) (lf 3375485)) (node (node (lf 14698111115) (lf 101165002383380) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929432590) (lf 990907379091210322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 138554908754148) (lf 107214866645050)) (node (node (lf 88859811120685952352403462) (lf 111057922941002) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 102762974726248130400518164) (lf 3326217) (lf 10469212184))) (node (node (node (lf 79174032212100) (lf 1008901980485746734) (lf 79174032212100) (lf 79174032212100)) (node (lf 169332575797268) (lf 7969840193544191967244) (lf 169332575797268) (lf 169332575797268)) (lf 106389051217826615441096736) (lf 3227987)) (node (node (lf 14161191059) (lf 9298140911126400680014) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 8560226090190170095654) (lf 1613893) (lf 1613893)) (lf 1117024664621449384) (lf 107212048072720)) (node (node (lf 103914386137229) (lf 945847187588923430) (lf 103914386137229) (lf 103914386137229)) (node (lf 1513262256791076880) (lf 8560262131081817030716) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16712016057) (lf 16644595832)) (node (node (lf 7046766601) (lf 1044956066809110620) (lf 7046766601) (lf 7046766601)) (lf 66526426882133) (lf 3408159) (lf 688152)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 7453232278088559411208) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 51133398278219) (lf 3408183)) (node (node (lf 1206980094371930116) (lf 12885590080) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 94902964506261946789871642) (lf 945857086750343188) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1892581) (lf 3408225)) (node (node (lf 1237015) (lf 882780300131205128) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 972878686527881266) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 963877533110681628)) (node (node (lf 1269911) (lf 127555697705055) (lf 1269911) (lf 1269911)) (node (lf 120410953375891) (lf 1044942872938086468) (lf 120410953375891) (lf 120410953375891)) (lf 139104597278908) (lf 1135030264486920288))) (node (node (node (lf 1155205) (lf 95668786282536) (lf 1155205) (lf 1155205)) (node (lf 4362461201) (lf 7969840191345168711688) (lf 4362461201) (lf 4362461201)) (lf 68725718605909) (lf 3178821)) (node (node (lf 11745222795) (lf 131955220676686) (lf 11745222795) (lf 11745222795)) (node (lf 4362575901) (lf 7674728321559367811092) (lf 4362575901) (lf 4362575901)) (lf 7315693637) (lf 3285391)) (node (node (lf 10330573015638421438472) (lf 891789698409218060) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14832771269) (lf 1098981675520393276) (lf 14832771269) (lf 14832771269)) (lf 2007157) (lf 878304194132918326)) (node (node (lf 15100813469) (lf 1098986069003329604) (lf 15100813469) (lf 15100813469)) (node (lf 64327135158293) (lf 1044953868054364248) (lf 64327135158293) (lf 64327135158293)) (lf 1135043461647171776) (lf 113259361976336))) (node (node (node (lf 13355901063) (lf 8855401018067335692328) (lf 13355901063) (lf 13355901063)) (node (lf 102266796662930) (lf 9003056017858387312648) (lf 102266796662930) (lf 102266796662930)) (lf 14832853149) (lf 3293515)) (node (node (lf 936828446616682632) (lf 131956428636256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1441187619047702560) (lf 9003056024455457079316) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 66528037642281) (lf 3506557)) (node (node (lf 51129237020685) (lf 882786897200971796) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813078204559) (lf 1098997068683182168) (lf 113813078204559) (lf 113813078204559)) (lf 7986667575) (lf 1080971125435793466)) (node (node (lf 127005875314855) (lf 990906273606893648) (lf 127005875314855) (lf 127005875314855)) (lf 47834326425623) (lf 3326221) (lf 11274616856))) (node (node (node (lf 92368641532036) (lf 105565330604086) (lf 92368641532036) (lf 92368641532036)) (node (lf 11437512784544503578646) (lf 972854492574449676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123709890961617) (lf 3408215)) (node (node (lf 14161240211) (lf 981902372551442516) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 9002983976757023670310) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315742795) (lf 107212852920344)) (node (node (lf 8117288054694580748428) (lf 1098969576328912934) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16174948559) (lf 1044938474891575356) (lf 16174948559) (lf 16174948559)) (lf 8389615707) (lf 981897981551394894)) (node (node (lf 101716168335497) (lf 1099005860212703327) (lf 101716168335497) (lf 101716168335497)) (lf 66526426882073) (lf 3162407) (lf 16643981336))))))
set_option maxRecDepth 524288 in
private def p20852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16742a94a45949e296c1dd8a4497ab136c5ea4c13821e05a2608c40108f1303605d80e0981711ac1b9847a98070b9c25f82fc8cf312f433c46578386195a30bc08d04210396369861681bf03940ce80de97f7010c0e7427f85b209fa5afc02d05fa01ac18ec31d0c812c7e016802914f11ae601682fc873f0e7c475460d8dca1832355c69f0d4b1b6c2f64117880e045a32bc0bb01c5192e0e080e48c0f030c1b245d18176037a2e4c6390b8b1a9c35245c38b06051c15145338a760404131449b8176061e0e080dc830b06140cc8186883b1354027830c863b1b542e8407981ae01e2047c08f098e2d6a109c4ff1699023e0478a3b099a2d1418e8213169a0bac25a8b5d05fa190c2e486b909fe302218ec02d1835084e10982e71835084e60d8213011e28ec2658b5f094a128418e863f0c86170c2e4864b0d7214cc5ac841d0662305c5a78b5d0b0e1484288441d8a66132c5af849b063a190c2e486970b8a2a8420e8b5916be2d742c3845302be29cc19b8b4f0a42233c2d688ca8b8b10742998b5909962d7c24d831d0c86172434b863f0b8619cc2e280e7185a03dc1cc8b548b8b132c5af804316ba161c60c84528a67132c5af849b063a19042e286690c7e170c3398533083a109c5fd8b55154214c41cc80e708be17fe021811a8a67084c0478a3b094a12841988335067a0d445ae8b4f14e60334290837889370f4c1e683bb15422d645aa80f70cad0c7625a82fc8427132c5af84b5099a2d146018b5d0c8617242ed863f0b861aac3258607011e28ec2668b4505ce02445398029012a2c3c0e38081003e132c5af85010936084c5a78b1f182e0c7224ec5870a25126e01480cd0131023e0478c1a89332fbc31f408f8bfe1264539808f161e132c5af84b5180618fc2e1860709962d7c24e8533163e126c24a85ff0102007c109c4a3042512662658b5f093a14cc58f849b0932125424985ff0102007c25a84a3180618fc2e1860718162c3c109c21305360992605c0311849195e25284a30776304224ecb5d0bfe132c5af84b5099a2d14601863f0b8612745a6809501222c3c53980311819127627f85ff099a2d141738081003e00642658b5f096a195c355832506a230bc5a584d1093a302c6098679167130be252849f0631304e0e381c9161e304c58f4c0b85ce020400f84b5094a128c35a86b90b86172432b8643064e0be420e83bb181530b6298853316aa040458f4c2b86722d32614c4ff0a1d17fe2ff84cb16be129401c8b5d004a148c2668b4516ba12d46148a73044e088c59c8b0f0b12140428686b90b92190c1738c01154209ac07a8b1e985300c461486430b921ae4288850f0b12140459c8221161d30a61738c0106022a841dd80f716a9309e280850e983b16242884be3807201da2ffcc1d16ba17fc59c84cd168a00c41138a728bff015457381f3096a132c5af804900aa2b9c02b8b4b09a2006c60e8c27161e14042c485ff0b862f8a2ffc5010006071425185ff0c0e0754109826b04f20a6c1338b1e984f30742668b45006230a260ecc1d161e309c614c22314e5309e60e8b0f00aa2b9c2668b4500ae2d2c26882e90092006c25a82fd0c7e170c325830b06a212d45ae82fd0c86172435c8697038a132c5af84a50942309427f8b4d066210741108b390b1214442908b4f066a2d641e6816308a5309625a82fd0c7e170c3558b5d093a308c2998589163e304c59c4c1d80aa2b9c2668b4516ba015c5a581c509a20ba402484cb16be12d42808c1d0a0207141138b390b12148c0f9822d0a1a074c5ee86b498470bf42898c218c86307e36386b8983b29cc04382fd0c7e170c303822d0421306e2668b449833056c08a4c1786a20d6c5a584d1009a0c2a18ec255039212d4252849f0a66127426884d316962b9c030831d182e07ac0978284982f07ec51d8c1581960262609c4a3054e0992608cb55084e0ea2607c6570da618fa606cb5d0a0213345a282e7098e2d6c17e86430b921ae46044c0b87522d52604c5230a1d301e00c8013180b035c03b4c0385ce3004550801f00260be417e83cd00622d64539817902293006260803307a60c025ffc12f07d92ff60d6819708f217d4372869c97f710742138b5505da14c4075839897f3057c04f4515827a159c08ec5e70d4e1b3a08bc2d90242157414085670c3a1b94364407f823a005408b407d80fe004403e45118a2a12342884bf781e6044a5fac4ff0a2503ce07980f103492fae5f585fe97e7017c01246538d36194a32fc65f0c0d2fc6369865697df170c3254007800e000426981d297db192c5f5c6d30d592fa6369860697cf001c0018501042119e62c485128b97172c33c46af8b8a1aba326c5c50c992f9632d86c70ced2f8e35a85128b9b17343054be18a262f7e32b865f8da61ad22e6c5cd0cbd180630086d50c112f7636985fe97b70bbc1814bd981ee046a051c1bb014605fa095c129025a0092093c12b024e00925ebc15108612f5603081ea97a7189c37286d697a303d4131455980e201cc01245538ab2128c2a9480b880610041fa880a96872f441d683c116852f465a283b516a92d86293852516c12f3e29c8262979b066c0cf8182979706740d081828df7053c15546f18de21cec11f86fa96ff14942938b7e8de3090412586f0979305642184bc7807a046a5e2c1b905bd) (ReplayFast.packedGroup 6 0xdb446046c3824a33522f7c6290c6913de29c855489eb13d424f84f683c3053c65240c18182078411b40c988d60ff409186c308f9031e0a182d7035203240b280c7019617a42f28134819317bc2f585e50b8e032409a4ced99da055412f4cf180960712677c1a3051133b6299843099d7041c0d38168999f333c0b44ce9806e01da61cc0ad059230e2673c0ad02f9170e12b85c299cb095c1514ce38c3609da66ec445036633722d4c1250b51338607a825e99bf04bc1f74cdd8806336e23c86258da616422d4c46f05ae157c12b827f0c4a16a266ccc5f046d10be17a82f3085d335e061823699ab157c13f4cd3865610cc0d08364913716042bf889a99a30a2c6444ccf8be218b2666c5e50bd1332e0f482868bdb11242f64cc9842e08d2663c1d90465331619a8434991f05646478bc89987136c030831a99830b1c6494cbf842a32f60618234997700c465cc2fd196f026465ac5df0c9132ce3578640996301940e884dd041932be10e82ac96cb2dec55a83d316c932b63698478995703d408c4ca98be218e2653c4c7040e2fea0a6c4c709e5052e0a5814d0ab1329610a82ac9923050c15e8c90994705440c146bd8bbe1af2650c1fd18e1327e28e8354993b18e464dc5c508f93266018809c992f015c03b4c9588920c1a649c215055a068463e4c918b020a92647c533055532362648bda99171afc31a4c8983b20a1c0d18236990f11f4635813c990b0b7c36d813c990702d41ab4c81814a02840124c7b98f60fc263fc0bb18fb085411a4c7b8a660aba2fbc6a50bed1b86198834a8be717cc3704c79838602f40714c77828e160c1524c4f817630d2616c05503d1308e26c81e897fb048c09e44258afe10925fcc32b08652f16084816896bf02ec11a46e98072073a373c5c9060d1b9626184f28dc700e436346db8bce18e236cc03900f51b562e586448da71afc34f46cd802a30fa363c4c7039d1b162fc869c8d87171c34e46b9832e17ea317c62f0d511a9e080853b04c91a6e2358bfc8d230b9c611468d8ab61a3231ec2e716bd185e5678c4e893b00bc5fc447b897a1272211c46d08450ca60168c2c86030b9c180432585ce1ae2186c5030c2d01e601a80788423071c10842eb85d60ca2183c46b08f50ba6174830685030ba418641d585b20a020e2c1c503a9074e0e281d283af07140eb42a185d60c9213ec2d904f909ee16c827a84b30b5c150422f85b608ba0e4c1c904b10b5616a8bc485bf0b5416f42fd85ce0bf217cc2e705f10e5e176839686130ba4184430b85d20c2a187c2e9061d0e4e176839287370bb41cd439585da0e52212c46d08490d5623883548beb18f42fa463b8c7a18ea317c63d0c5d189631e8624832f1a9c0cb45f18d4e17c2332c6a70cc918c635386908bcf1a9c2f346158c6218522efc6310bbd175e31885d68cdf1a6c33745dd8d361772360c6c30d8119f6366867c8c371b3430d46bf8db61b62347c6db0d1d19ee36d867a8c531b6c31445f98dca17e22e3c6e50b8d198e37286628c4f1b94313461d8dca187234cc6bf0d891a5e35f86988d131afc34441498d8e0522342c6c70d2d19ae363866a8cb71b1c32d46138d8e184a2edc6c70bb519ce36a86848cd31b5433446118daa18422e0c6d30b8117f636986728b531ba42d445fb8dce16a22fcc6e30b51065e2fd81968beb17f40cb45e98bf2065a2e3c5f5032d05262f48148801f171c00745c18b82003a2f6c1ad08d611ec34f86db0bda050c0b486d90b02164434e86e50c4e09b4151429f85ae0a7a151c2d705450a9616b82a487c311bc1f043e388de0f8a1acc47106b10d5e238835686470bac191432785d60c9a190c2eb06410e66176839888eb11ac23a447788d611da63ac1b908f10c0e177830280eb07ec03a4c4985ea3122605c1b7181530360e08c0c98030b9c60045c385ae170a20ec2e9083931ce2628bda88c311845eb433185e60cc21d1c2f507450eae17a83aa874b0bd41d2431b85e20c6a18cc2f106310c561788314862f0bc418b43a985ea0ea2638c4cb17f531be261855098db04e4635c6a10bcb1b342f24c698bd605a22fbc5f7032d319e01982fe98cb12a42a846818d4e1a02310c6cd0c41318e0a7817c83cf07940f3801118c3127c0e74c5f818202fc0124c5d8d56314a17fc2e705fd11e62358478959f2b3c1d883cb078e2b02567cacf077e0eec5614acf959e0f4c5c943a785ea0e9a62dc3bf17291a362378423071e1a3434786e50db61a7433f8c1103120f8262cc401088e314c62bc1ad0d5205a42f9c63d0be5108e0a38583071e108a23ec46b08f90c0e01d83029013136427943f7880a10041fb880898ab1a84365c6cd0d95314e23581ad088e11e2628ca41141605745094c4f958e2e6c1d98b96989b2b745ce83bd17750e9e29d8101074d312e1798505096501d601c805500e9312607b83a8988f005c00e8074988b01540f54c43842a0aa2620c2f501ee0e9a61fc2f5074d30f635885d58d36175261dc2f109ae0c625c1cb8317120d4c5c84c39829e060a61bc5430b2130d60dd80a701c130ce0de82e2986312ec27242fb85ce0bea617c3ff07fa2382616c4bb05fd309643988a9047e1f2a533c1f703e2299a515ca2b03e6297260dc539055d30660188301897e0c02323c69b0c8d305e2668047039d296e2658550949f)) (q (ReplayFast.packedGroup 6 0x28f600082fc83a71354027860503a528665b08b530a462d42301c603147a07cc50c460383ee07c457442519bb6180c1284beb83623212367c10710251b260ac82ae86ab01840f441498ffa022e04588e48217134c6de8beb09c503a60d88d1c8117101c202890280cf150c6d2847c801f150c0598471035e159436786c90bce19940cb8d210bf204e409e835501d2022c2bf81070216019c0a4800e99f333ec67c4e158366101c2ae812108fa1a842f286210d96379409c826d0ac9384e2918b8e985f30bc48246b98aba048435c4e1180aa014c1444e0f8366194e203847c8c0318040e946058c0a194c20e4e0d805a1a4264ec1b9193930ee0308c3a9a3b34740ea4e0b870e106a702c1b11c0931b6636847c9c13043409c4e07827206340b24e05880e327263ac1a301b9172663a85c905a9327664e82d4987b30f40364e0383ee28aa2b3c5730835027e2ae85668137027c001809a9bfb00b46fe4e0180ae30ea6ffc499064937f6036831d863a0c92582cc5508f9297e0dd80a901b91b0658281f114bd1a8e05d82308a531a8c3608528967f150c59f4dfb8332068406e45cf805a012c6de85cf00d937e60dd817c9bef12446a2400789a6138c35686b117ba191c00382fc9beb00c46d1cda305f937ce0dd80dc9b970a0c6e58d949b13012c31f86490c822f742eb86af1b1135ae1ff8d6a819306cc0644691897e1a426d0c03105f9342625b8da0901706b4684468d87f61a322f6c2bb0bd90fde1fb880a98cf12ec6334de780620bfa686c4bf17e933ee2038cfa99e3080c6f34c9583ea33c260cc2bd1a19078616581e097f306b464a432988ba2fe2173c2e718310c361738328838f071c1864dd786fa375a6f8c199034203826f7c4bb064937b60438501042137ae26082fe9adb010c6b64de9806e04626f3c4c30ade2022608c401182137962ae827e9bc708546d44de1837e12220cfc19f033605fa1d0c01b02520e826efc20b00f9377602d81a49bb7134c0e946e384121b8a6ecc0bd03491c2e38584b2985f1584617490d87f633fa406c6850ced1fbe201844715a91f563ea810f020e1fba3eac7d5021a209a220c38f08822b42405c80b101a202c1fc890c9baf115c66943fd918a0ff44644c05806a30126e9c4cb1ba53756265803f1ba707e40e74dd1840a01ea6e7c00105fd342e10a8d0a9b0f132c6c34dcd83f634926e5c01b04c537260fc8c169b8f081401c8dae988b07fc62245cf97ba173a6e2c0ad00fd370e09c8cb38db60b7a618ccb3186137060ad85fe8c2708b43094c098a0230226dfc0f5022532e60658cb89b7b134c02581f503a536ee65a82fc9a87350c65a83009b73234c1b688d49b6f03d402181189b6b048c0d983fd18da11e2483cc0f06010c9e27f86770b96196c322832700060c0245ac4ff083e0c821d5c4ad075521ee45a8907048221ea6d9c0950a0a0cc2652cca511c136c620586738ce619026d7c05500f536b60f78c709b5703d42ff4d8989c636240364da982b20ab26d3c4ff1b0712fc6c14c1188d611142a08c111b4b31542b24d079a0e20aa6d1ccb309c536860fb8d5a9b3f013c0e94d9d89b23652314c62905450bb62b1840881db0bb407680850b81366e2d9841a9b33054421a42a181120a826cbc4d1009a0c2a150c4ff0541365614181ea99e3134c6784d938506098a5f0c08909fe2f84150461383a6093c301c6130c0536462138c489b1f0b7c36885649b1b130c29b856f0aa935666ac85fa9b1704cc0374d898486074a6c3c5730aa936162b985528da318ec3684d4f806a353a6c0cd810d76144a6c1c2ff1842143a6c0c64718010936116824c9aff01b461e84e29afb022404c4d7b89a2138a2eec5dd0d7535e602a8ce88bbb17746af4d778486092c4334d758486143a6b9c537187d35c62b784ee9adf175c0374d65805235926b6c17b022935ae0918cff1ad3047409c4d67884e0e8a6b2c0cb00d9358e2568550988314dc6204d618022006c08c4d5f810e02626aec505012a087a6adc52309c5326e64d86229ab311c405a81969aaf136c03081ec9aab1344174431b87ca015c18d4d53811a140c1934d5188fe104a6a7c0571809353629b854e9a9711fc20d4d49808a31ca023c047099a2f6a6a3c04717b5351625b8c089a87021c04e4d41803e046269fc045191934f626185549a7705e45e34d3989a234de02682809a6b13446184d3387ca3102698c0371a5f03dc08c4d2d808a2f6a695c4c9060534a626283029a4f14dc6244d258072348e26581ce9a430b5c2c085f899cf06740d08ce69a3f0aec160888e8abf0adc092855f04ae09fc68ec2df1a3718743194d199a32346c45e83710f8d346e1b9836d0f7d34663e488bf06de237a1d0c4a906320e841f84d178aba095c13e4d158b02164a664c02518be3322689c235046e08640ee84b2993f02d464f4d11815206ec0c14bf3834a33f45f94d0f816e02e40124d0d828616041514d0b85960ab2684c44902d518ae310862a8da71b4c2ca4ca5994a2392683c36d106534161c0831883ab04842ae81d4985f1fec61788d299f333e43ff4d03825e0fc2643c1b3190d34060d9813c99ff156c2b24cf7824233da67ec0ff01f6069267dc403119933e620087f68033004c00c807a99ef06cc2038c8699eb06c4679c2c105bd33560a782ac994b) (q (ReplayFast.packedGroup 6 0x2636770894f08e211ac111898d1402140429284bf0a1e3b1c1ba4ee1819e00c4238846b06ee19a43208c03140130f62338c3c985b1ba424f8c2c8dcf06e437344db80c2136c18c48cf919e151c2a188cc8f1f1e3c3c885450f491e3e2a385430f1d2fb65f68d7a86f70dec76fc66b0c853b7610088089db7132c2ab4ed98bde0962312c4450a8e1604312847488fb06dc1b9847c9c73144435e809a98e70104639485b9c72216a76acd1f1da9218e0128c5f00aa08da42dc85b0a8e218a76bc2f305de0d3276ac8ab05662262769c4c309de12a469e4ed1895213ba767c5af0aa53b3626b84ee9d3b1f04465824b113d30f6168859e902f18dc31986210c4e3a7413f4811809a148c25b81f71879203e40788170482204215ac84310260ad44224ecb89763682346c4bf1b4110e621c868c9d6b05e475a4c838a3a320a1aac4db06a92fce1788bf29d93308417c4ec78cd21ada762c015003601ea761c617159e0f241d78ad29d633ac476188710472229a761c23d048e219a760c2ff1d7f113475ec6850c8521e611c824710f13aee0cd82869d7302ec06e4eb796b607cc57347dd96b607dc51d47db8fc21f7412087da961713fc2808b0a9cb339643fe45cf845a173a420c841108e090442c45cf83ea173a75ac03d17b13ace46588b706da23223f1c23d0fc53ac641f884504822142757c7ed0806227a756c8d307f21fea743c85310961004427453b8a763a1a755c1b103561f5a754cad107762b12751c8a51d46229a67dccf919f61fea753c3ef07ed3a962ae827c9d470db444e47f199f633e43f847ef82121fba750c215029e0b241564e2b8b02050c2c9ce2b0b252c16055813e8c5f2fe43178c90921b150c1fdc3fb160a243274fcde51d3b06341514ce38a8210042228cda993f199464f400f87fe156c091800e838b013c0e24c9b99c618da5e2c44b178930be1ff8c2e8c53101c727461f820e048412b81431c96326c2d186290c3d2f4e5e98c909d37090c4374e9990e61f2a2f9c2c50be51b462a181b519e61b4467f4ad9820e2b6274bc1b908f93a561b987fc9d0f04041d44d779aee3a1a70dc04f1c353a4e01a80768f5f0b0415f87ae9d231ccc11f87689c0f069c0838e069833095c60c487391ca090c4394e8f847e1fb2743c7bd1d1e1f226bbcd771d0d3a3e12087b49cbf1e9c3fe82430fc933ee67c8e5f19f53a3651d80cb14e53a2e15d88209d1321bc11f87c6822f149c08b4e8790e208fc453422f816a08ba275c4eb0a592b6612b8ad89cb339643fd425b84b60b4a742c2b9111d3a0e10281fb050d07fe14281ff051138660d98e189d03048413d4877848221da5b8cb7116df148c5b74363817a0d8a73fcb5d0a462d6a63ac4d11a112bce026804b15e5066e0cd8c749c8332747324883824604844414e3d99ee38f2411c2b3057e0b044114c2f824639021fbc3f719f230ba73ec8a51ccb399446f4e7b9066090440d4e79919639de120886c9ceb02ac06f4e7384520aac10f4e6981ea39a2329c0ab0ca539c6439824111c939be12088729cd339a46874e6d857e20da735c4bf1bf92cfe1608b3e82cb06ac15f8e5519520592734c4b104c5399e15782d29ccb09044374e638ed20afc38c4a5b8a72296a02dc05b0631393612b86c2999f101c6674cfb99f62382719c1090896100c7194d15833639325e9cbd31a292d4e2028b529cc3041c0d385431ca1397e20288c88c5718ac14f4e5d8d4e0a122f9c57f088605142f94e43880a390a72dc1a7080a04242a08e509cb30db43fa4e57888e38ca72ac1ab057e0b7a713c4451c4d394e0fc828896a704240d882c308960b7c31b86390bca17c45a945f382d217cc61b4e51824215746b44e4f820e11247194e4d8346038262ac41b07d9194e1c480de813f06cc3298c55013d392e15c80c6813f101c04f4e2d889638b2667c1ad199d392615b8c9c9827050c15c8c129c8f06ec05e80a907020382722c1b3182115a662a8568999f0b146674e33834e11e4350869f0bca1a945a9cb530271333e2248c6b8a8638cc23c4ad998320af40a18cce88ef15042b24137888e042423b8c6b026d2b5e56c852315ad39060d88e409c8704342a28d689c83041c15f8dc29c7f0fb41f4812d063133de17a82f107d132c617a853b0965027e0ea8cf71962027a71ec12b07dd38ee29b85549c6f150c71b4e398a8a150c42e4e379c6611d271ac36b08e938ce350869f0d961afc2b285a1186d38c61c4852c919f23a42a288ce9c5f38544454e2d8b2238ae2f98168993f0c7c64f4e298b0209622c7c5430b1d389e16085c8990f048c6434d699ad215920b6c10702d919f61c2852c87ab1a8433e83d4825f04bc144416d858a05b2656ccad0b29389609283e08da711245fc82c50da5315e083810d10750c1e62b83068b1f163c2d085649c47111423c4e21833210c270fc1bb1bb114a61b681b30a51326e0908de48dcf1b9c16a41d5836607542038c9a987b30f46bd45298a5211f2666cccd027132ce0d88107057e32cc09d46db8db604ea70ec3d90831386e26a830e9c33101c70bc13d023a15926dec6ad17ba34726d2c12f050d367e2d885529a3b13546cf4c8583560b0c16f413f83860e1c0704135820e04d209dc13f031204ea62cc10f18b12d4e0c6816882db11245fc86ab02d92ba62a181071579) (ReplayFast.packedGroup 6 0x27dc1e683d1137634b44b5444f8982268a1d2c46d08d6235a1bac5a70316065428a4339918e23742a088da812302f461a40458a8e23e2013c31f012201ec02280270a4212e4238846b06ea19a433786b70d620ce448f8ef11a110ce602b8dd113290c7e1d18d4681230114290809100f611c423583750cce19a45f786b71aaa271c2c38510812301ec02280270a423b8c04880450a422012048c9af06722702013c521097224447718ec70cce19a45f786411aaa300417c8c03064a0f341dd802700620c6c28182f907760f3418f8091067a27a2048c09105e60be41e6832518020cf44b4892b01ee015c012431f877612744e2404580f612e402289bd1d8e27cc22783cd07a60eec4fc896d13da0e941f289c91aaa2fbc001863f13ae0bf4018831e874b03dc237846b074a115c469444f897226f476389f308de11ac1b582f90c7e2fbc2fe8d55101a27244f683e511a23b746ef400388e211b40014377879a27ba181c9fb13a10bb634b844e808b1a1c4a6804505da27cc1d1807b08e211bc2358303125e03341bb866717de17f469c880d139227b41f288c48d0f0e8c3354045874601144a6866b80822f6a022c3a3060624bc03d847108d603341bb866717e226344eb833917b627e402283d112d90bb61d1807b08e211ac17683c313f20d1419c894d13ae263432c866906ee0334181892e85db01ec238846b05da1a1c3358e20863f0c7c4b749fb8062263460782fc863725144fd893f122612a418d45039282274c4e78eb512c50236238846d011a140c1754dd18072374218dc31b128d3bae27f840d17be142a772c40d1dca19b2771c47108d610341ba8c498cd21962402cd550c9e19ac238846b06e90bb6237846b05d912d6236846b08be119446b43a3899a0e8c4de807b08e211ac26389bb0a420dd433486b7096a30744d244b5937611c423589bd0a420dd433486b7096a309c1108980874701ec25a8805074631240198eeb079a3b1c17c863f1dc617f44064eeb894612d44fc896912223b1c333866913de2fbc3208d5505f2271c1dd8d3313d1312625a89a318920bf4771c36b0c7e19045f786691aaa24444f689c913e60f944688ddf868e0cac4fa491188e211ac4884c4988de11ac1e3856318920bfa468c46d08de23424fac47108de22e21d1c80500f6128c25a847108d627d40188ec713460bf431f864117de2fc43348d55131a0dd429089ed1392275c4f9842707ca0e8a4fac07b096a27d41dd880d0b96364632282f88007193c5f7865b0c7e0c8c00182fc93eb01ec4028d91086e128c25a847108de11ac6ef8d551d8e27d41e98c010c8219a41ba852113da27cc4e483e507463b7622b89009d8f11bc23583c70ac60be4624c673081127d625184b508e211ac4fa82f90c8219a46244ddf896a11c4236846b0c9e2fbc335865b0c7e0dd417e852100060c8c4b749f5894611c423589f518930dd429089ed12da27cc69989c893eb128c25a847108da199c3348bf10c820bf40018323189227d419e89cf1a6627026c8c4a3096a11c4235894d0a420dd4333866917de19046aa8c0105f20f1c1dd89fa931b11c42368eea900b01ec4c684c71009312619e896293f72514499893f1a66251a402c4b5125a27ec4fb83cd01a220124fdc4b5005a268c4f584a31b2231244b583d313f5364621389d5064a18fc5f8840d13f9263603d84b5131a131c01c8d9107a60eec4b58d2f13d53646238846b05f21904334852506e927ee23688c693eb0f1c1e689ef13ce36444e8466d88da11ac33649a387761b524c6c4c713f91b5617f86d5101925be4fc894d067a275a406c46d08de14c41c9480588e211ac1bb8edf05f119c6236846f0a620edc338880d072519c6236846b0b0e0edc226420b88da11bc1dd853104160c02336c587089912761e683d3138e3ad44b0420b8daa0e4a03dc9a3131a26fc402896f08e211b403d89310416199c3388bf10bbe19b44a780cd093a3bac4ec449d867212744fd466d9402103419d89d8881b11c423684ff0641082e1058ee313fd082e402896f00f624c4015847108d6082c0f7820112fe0344025837700da175c338420b80f624c4238846b0416193c33580d106ed082e4c689bf098a01ec498880512de11c4237846b0416147c1ba866d0d12103476e84f312fe135c20e89ca881b11bc23585610af627d4099840c84173bb427884d7139501ee4c689bf0076377c3338bef1d8e3bcc4ff820b00f53bce6ef866717de3b1c33786b10cd21adc4c689bf0076280429084b71de6138c0f7807a9de7280425b8ef18922143a6aac47108de35526efc47108d60ddc0628ee31bbe27fa777c68908153bb6238846f05d20c2420e84cf009a25fc278820312613bae04483229dd31b54773c46d08de03ac1ca4ee597e21a4a402c98d137e20146a489fe922314841ba4805900a276448886671dc711c42358e218a4e0dd2488c47108da2fc419084ff140120164c689bf067211c423589110656201445e4d6988e223ee23588bc900b28044c689bf008a0dac6a489ff0a4238841f981050b4e11c40c581950b7220142da8d6911f538866f0848917b23882488c911140226344df8d4913fe14842368ee2922328044c689bf08da11ac1b58d4913fe148429689109dc716e446c4ee1809a0c22763c47108de012402b83091395)))) (q (q (ReplayFast.packedGroup 6 0x10ec034458387461c0221dc5bb018616f417782f3015a2e7a0b5c7a30ec61e143cc87a50e221d4428c82d7028e11c40598583035e1ae2034c7691dae025c66087190bea16f4680842d00d210ec2dd816a80d316c4631872b0f221cbc17782f5188e1c440348a448e5732e43cf416b83521cb40b5872b04921d7a396c6a50d3e2fe439682490f3517d62de85f48e431cfc38187611cc21d8a2faccd1035233040618d010e422acc3aa873f016617d42d887628beb11ac5fc86a9085a1c0c3ad81450be92ace6808cd10bda11ac2d88cad0ea11c8666881a91982025c3ae874b15661e7c390816b0bd6189c60c4ab380460bcc17a842d059e2f1c3cb870d020e0ae45594d0185de0bcc1b5834686df0dbc1b9878299a7129400b81ce93470af44d14cb9887a1e62216c2f305ea10b265bc471195b1ca43888121020e392a390ccc1195910ee21d844308921e5a21dc72308761c82656ccd1195a1c5c38a83a30b6e1c9a656c4490eba1d2c1d185b70f39322e645844b08921e2a645c71d088a1c8a22dc10f0a8e38b2217c45b085d31e62078cf68a8b0bcc17a854481870bc417980c2803b007400b807698c712c42528556976f2edc5cc83bb177930ce1048c70885f0544217436985e20bd40908123156d030e0618368956f1d14681878695672abc55b841f156530c615b8ce28bdf17bc6424bd38b023b62317c5250c5d2e7e1c5834896e33b7c1bc4b67847a1ed25b2c845047e20fa5a9c2c918c52c1e4288243107d2bae40985ed10852b160d6843d060d1b6602b86d893eb101c0908d00938b151c201844519591f6662b810f0fb127062138468934711245e9496f8942358a32fcc270cbe071a488c12907d90ea629b83a8921f0b34619490b9216149c709490b971a14945cf490983860382480cb6512022aac1e38abc92030f241e58b6691ff2dfc5b848d1958e0f0c56244e780620bf432086af09c6139c26988d115fa158c57588fd160d084611685011bb6002410848fd840a349247ccec90a2121e6067815d013521a643c8869047a22ca478c03305f92376573822d161d001e25d800691b712ec2698da291a3190432186af183e37dc27148c5817608da460cc311bdd1846213853a8c130874157424f8c1218441274433805210ca437c35b09b520467778650900b12a425184ee8dcb14dc21383a88d1f076411b416b82860af40b54687879a379a33fc4271a4d19ee1168dec854732440a1862f0c5a0dac2f880e1012e202a12cc2570d421a743108627054609640c6820f04f60744119466f81762c12334c143053d199e07981188beb0b6409085f487af11e41eb867b0d3d18762d082a28c33127c254855687470aec1d14607996a026a300ccdf06aa3692298c35b1c0100be017815d013914562b786e48a0703cc6f4449d9bda357c1218c26891300b465c4433819620421dfccb706490e6607583bf0a620e62211c60104210e8e12b85810a860e8c30c8272874718743138e9e86530d5406184da833311240d68cda82af10fc21140458d1e19fa013c15706520114013840f03310ca62d7804482af011401385b5082d009e013847108da22ec02285bd004e11c42d781570b6a22dc461889d11822d4c3fa415786d6009c23880451056116c6f0415582ae0552022cd69004f01141b583a30652009c66985970aad0b8e0e082e2874711b423588d70b7211b446c85af0746158419480270a9e130c292852713f90e8e1d285b508da236a194c3290b5e16d40cc439d8b22322c16f4329874a009c29b836b06560ca21b2c831020e1fea194c36106520d92197c4b3065e10ca1b3c53717ad0ce60ac82aa863f27b41de89bc8333154c013407b8d6a309a022c4cb004f011419c8457063e0dac013804506720e7403d8471091206642198367116d0e7619c8dd7008905560aa802486cf0d9c1e383c3076226e421389b486cf26dc1dd83cd13ce109c4f7433988e211ac19c88bc86bf0e7471f4339808a009c1d1807b08d60dac19c82f506be0e744648367062212cc197860706ca21bc05e87c7093a090c46f449d88d616b42d988e30a8223821b3c36703460fba1afc46f08d6234a19cc045065611bc2358339008a01ec24e854712010ce61b5804506be068c19c435f804e0fb219cc32b06c90ca60d0835f086901161d2807b08da16d428a4027867211b423588d7004e0ce428180450cce11bc235836b06ca0d840d083e50652243a333c50306720114216846b08ba238a24ec42d08de11ac22e890e808b12742a3807a804f11c4235833900f6127401380448aeb056421a40278672009c1d1807b08ba19a42ba841a8a8b1174216449d86720dd623588c8867316d419c807b06ea115c236846f1212118c47f854112150dd619c88d106d6334c4fa833980f6103c1ba836b0746009c28185af0672127433384710a89199e1b083110b7213ba19cc07b081e16bc23684570671151633388c086eb009c1f9840f119a11c41b588b70fee0dd403280d118f21f02281c46f08e2140c19588b90a060cac03d84710a8a19bc20785af11e2151c47e466f88e211ac281832b117919a6238846b093a23b22a2c50308d611c4195866900f6151447646698a060cac23888b70b5e01ec23886678a82230a281c503074a01ec23685158b5e0ce2281c8d108da11ac20788d6893b) (ReplayFast.packedGroup 6 0x5ae2e286810c6211e423a842503120d4c1f140c38722030c0b583630e6e1bdc3c6847d0a361b12208c2f105ea340c1c88411003910e62a883eb0eee0aec21c855b0a8216046718591036e06e436b86f900d234840b587390a3a1dfa1f5c6ff0ef10da637f877906d2112c3b643698aca1c242b28463057a16040a182d7034e0da41f587370a521dec34d816b01621bda34dc39105e20bcc34d878b06fa0d82294c4710a510fae1b481a70722030c034877b0b923214238878b0c72065c33783ea8acb0af43bb85410b02164436f85f10dba1b2c0a1839119d612ac2b246ff8b5e1c0a231c77705e20bd437f434785de0bcc23183468e07106c2734701871e389237fc55b0aba2ada375c5190a3a1cea20fc2f105ea156c2ae841e8d230bbc17980ab069918a60d98c6c8bef06ec0538eb88bb7069c0d786ee8ba70b0416a44ab8962129425784ab05e20bd42ad855d0e16340c38045c181761a3a21dc2f105ea156c2ae843a8aa311bc23687928a8b0e1c2a2416b85e20bcc0b5454585de0bcc055834883270bc417a87431a061df209ec193015e02ac0c38065027914a628e8d5889cf0e4400e441f8f26340c3a443f98722066466d81b30dfd0bee33982fa87230e4438283f90ed90e461c8876e87d702cc37b439187e633da1c4c2c319d632a467a42e58a361e0a00ec2e505de00746698205168900762528017039e0bcc1c482e504122ebc25d81fb03de00745d8852309cd0e261728389097e12ec3718bbe87130e2400e80890062129400b82fd0c7e19243218bdd0bbe307c04c8c29039e0b9417881ef041207ec2918243174a347457d4389803a022401882e505e22e9c17e863f0c922f742ef8099071207bc10481fb177e2bf427382431a390e260628c4705c900762528017039e00741728205015629ca182c46f08da0e6a00ec01d05cb0c1417a82ef05ca2e4c1798b850962008c2528017071215143b8841f1732119c3b685550236185a1c4c3050eee0b9425884a505de1de42a8854317350c1666982f505de0b945c984b1004633dc3b78b45051e098c3a08b2904ae15d41c7876c85cb174c172830505ba01a439982430b761dd2182c7691d22398c16082b30ef207843a942e58ba61bd417280a71cc61c642d882c50ef10b962528017039e17dc17882f50dea066c1f5876f01be1bac17282f307021dac1828389149a28241c8808914950e4601880990bb2177c2e0864907220bea1c4c6f501be0e243ba83810ed614641c3877303de39ac6fe84bb0a521c122e9c629094a005c0e781ef0bee0bcc51f8b6b005a013434886f500da174c2ed80ab1afa29da348c629147e00b41798b6b01a2032c5b68a7704462de458884bf09fe0c94348863f015a0d0c5f8871916ea110c6a94629894a005c0e781ef0bee0bcc11382210c521c340658a7d14d229fc27f84bf0e060c92386ca4b141228bc52a84ff006212fc17e87038c7e190c5f48c1f1aea071a314c629141228bc52a80311abe1ae625f8dba8c5300b4026806d0ba6176c7358a7f1abe2c522fbc2f105e629245d0802d0bee2da41138a7b174e032c04484bf077d17de1788a49005a2e9c17882f3174212c427f86910b0a162476d8ba883d707f40f545f5897e0c922f5c49905fd160e25f850f18420c9218ec31d00dd071626a81c488b30bbc17a8acf17360fee56d83bd17710dbe1f98ec286c70dfc151c2f105e60d820b5c38106c501a62fa806902d61da40618023002e0bc417a8cc1022611642dd85bd0b6e0a8c38d87270dfe1ca4392872306da0b642a181b31a060fec38f42a396be083c25884a50b6e15442de8cc106de0a8c3cf879d15d21c321b7c2c505721d8a151ccc105461d8c3b086290e050a8e0e080bb05460dbc3d244598b6e1ddc25282b1002e008c0898cc106de17dc16c436f8f1e12c4252855119820bc417a836f0eae1c0c0878405034e35ac3908d030eb10dbe258802319820994395836f0b061c421b7c143034e041c54982570e8a1d442c0845a85b31c5c39483a30e29096622c842c82d701a43b484a5002e17dc25580bb14be243c622823680d31da403482d906de16ec38c82790dea10dc06182f305ea119466085b10b6e36640b580c30bd61e843ce87611136302c15d82588bd70e8c381875f0eaa1d741b88e1486df1da403486f5086e17ac2d880c3198216dc2de85bb0e1a06dc1b7870f0d721d32387c51f036e0dbc605869f0d7e1ae43a8873f0e9e160415d8c368d7312c425284af09560bc417a8d030e161c44486870e8bd716c42528cc1018610dc37a85eb002e17da2f5c7510e7e16f42dd82bb0e9616dc1b7874f080e38da16cc76900d21bd421b80c305e20bd40d485f519821ae416c872d0e561d0c39f847101660aec08382d7028605a42f585c7023e048c1f887468e5b129400b87510bef33440e742d98d72330437a80c302b60b643c28cb70ec50b660d484370e5a1d5423880b3058a0b640a2875b08ae1d74719875685b3048416c85f719d51cb60d4843715b11ae637a80c30d7202cc38346b98dea1ae4380872b99a2334a35cc0c30e56330435c81430e051cae23887068d73330416c81a90e221c0c35c81970c5a306235cc4b1094a12bc25582f105ea047c09283f10e1515d617982f50ea615d43b845f58b621da221dc74b1a061e52034c6f50ed2)) (q (ReplayFast.packedGroup 6 0x12c2698d7e8a8b015c749454181ea0092285c0530a1601da294c57b09ea16e420c451d8d12102228dc7b50f7a08e43d9450b81563452278c02918290d7e14582e3044e3aea18ac31506be36ca02ec403021a0afc72b405980ba01640d2416f82de0692273c3ed0252046215ec2bd09ce2b4c1e68ac089cf0ed41db8ac6857b3aa456e41998b020af40cc4135835604d2259c52b09633b442a744af801a001404c44ab8a42309a02ac0550406308a252c2c30dcd11de25484a309e111d60a28ac487eb3ab41fa84030ff111660f9845888c708046ce44599b120c320f5c4d903d5111e26c84f087570eac19844418156061a21dc57109e910e60d881231b8509660a2825880bf017c6ee442f836e338a0c4c5810311093e1278dec80c7136426b8063004908be28e822e838b18140e2406f805a34e4026865517de175c356806f080a34d2216c02b1b15005e00b8cd8865f005c1974155802e0552212c01710c5052e00b814a883f005c6644417802e343a20ac0171a25104600b8c80824f005c093412b802e04aa200c0170ab1009600b802487f7005c25943f9880638220a3c6370c661884313814687d712fc31e427f84fe0d2a09bc403026d030e0d680c280470f0c011435f89520d7a1f1c4c10d0d0f660fd8c2c804f009c4b2439d804e26ca1c8c02712490e3e01389e086df009c4ef4369804e25d21b1c02713210d8601389988693009c4c24347804e250a18ec02713c50c1e01389cc85eb009c4ed42f3804e2792178c02713850bbe01389dc85cb005c62f42d9857a38aa151c1ad060d0a7615c861e826f069c09b425183e6094214dc2c51c9d05b60d3816c84ff0d3c22f833084cf12fc2854259888633aa0f0c0271351064e0a8845f1a2106260a1845a82ef06f4651416b8802388a0abc4651795051e30e827e827b101c635413987ca330a034cacf0c2e0dbc1fd4023878e0ec45ca402187860f041d68b96803b0b0415f883c802f0e4400e813d0272005c22b8412802f04f40348391003a0084011801705ea051c3b787710eda0464382810d071e2a7c2b98ad30a8e0d1c3bc4147827a0e44209801c827304f42168138827b01a41c8813d00420bc417982f51a0631e41b087410eda1dac3b9870502420db40ab4139872204e400e4069872200740a3802108fe31e4034842f0273005c011811900420bbc17a876f0e0a1db43b8810d071e2a7c5608ad10ae60f34569406988fe0e1c0108719002e008c08c8c7907220bd43b787050eda048c2ed8107088204e43b885750bc6096403482b90d4a2f143bc4147828e1dca0abc10d0c51051e0ab836b0042051c09e851f07223274378824b05820afc15986fd0dde078437941578042051c1b5813d0722327412082b105820afc15981570e7a31fc3b1415781561a4423382290e26085438b41478b6e1da209ec7750b66008208ac34302f9030e2238c1281630e1c73a4069828e050c3b88719085e104a022c02d0639008638185af0ef201143b6843f004215d2022c0690ee61db43bb854109ce12c4252854f008a1db401182ef002e0bd4058847f17222ed41de8119159902c63b684b1094a153c01182ef002e0bd408c8c4c80d3139c239841a808b1db41b584b1094a153c0108777008a05ac05880c3027a04541a98068822b0ef4011801705e20454564413d85e2030c25884a50a9e0bd45d1804506a60dac17983610ed5030e0618776816302c43c78465008a0dac25884a50a9e1ddc1c882f105e60bd409e8bb917460d4c20a83d906c2055a09ec16b008a12c4252854f077a04f41b582ef05e20bcc1a98ac902f20d2a0b5c78f096212942a782ef05e60dac1788b830279055e3c281930f02047c383413d8ed60dac15140b186d60bbc17980ad069101a603482f105e60f641b081930f0a1c6c72d8706808b12c4252854f05de0bcc022878f1711011625884a50a9e0bcc3c780b105ea2eb41da8045077a2b2c0bc836b05de0d2a08fc55d1c8902c63bb80b1018715043bc40b1896212942a78023002e0bcc17a8bad077a045456540698ede0e3c2ba404585de0bcc17a8b8717560eec5d940218eda008402284650a8a10bc3bb83eb00d216f43b440698b020adc03481b503621bb2034c54107220b7c1ce8637087e1b2c20f8476808b1ddc1b4871d0962129437f854f05360e44011801705e20bd408d845905b2340c20b402187d616041b4877700421c8c38e8c8b0a820aec1fc4021818601141f58777004210441d1874480431ddc1f585810962129437f854f05360e440118021095e0bbc17982f50a8211140ab8c4d082201a4133821f165e2c6414e8b7d0b2205dc36f83490b8a38d2022c76d086e117c02284110eee0fac16b839105e20bd4061846b02ae01a43b4816b0aba107c1f88731028e047c25581b308f21a8434e85e50b8e02c409e86f482d710dc0b5846b0b020b5c1c882ef05e617ec2e2847506d602b41a5416b82ae01a421b839105e20bcc0c482e506c20dac23a816b0d410b9637582e50e6906260ab85bb0ed105ae365847682af16040dc8c3081870fac3bb841107461d2a022c41107d61ddc1c880c302d61e5421d87970e961c04022815682d70fac3bb8411018610e41d18746818715441f5858105ae0e44231878b0f121e1c06181470ef605ac31c85fb0a3a1cdc03482b705a9) (q (ReplayFast.packedGroup 6 0x149c3e4474d80120efa3a5c24b110d1cee1248245114d1ce665e84db04651cce3998a9104de2cb2399c26904d62b32154c01d0e3e0aa415e45ff9b5617fc07882888e3707b414781e88e33327444f467d8cfa046409380f505111c3e3878e8b106d1c3e16282b911310db647388e306da230a0d2c7b310a20dcc4274175856620820b8c17502e2069233ec0131a81197e093828880471fb441288a91cb621fa010c023004219f41e6865e8cfb008439c8b9a855336a429d82a880472edc0118b9d075e2eea32fc3b717250ca6194850e84cf1c6c3874265819e034450341e5802a09920c0c5b903c9045608a818083cb16cc0f2424f84ce0c02109c22d0215079610981e50cbe093a109c67d03ca197c20d851f0425197e33e81e50836147c5a28b5d04462c3c46e865f0def0cdc5a6467d83ca106c3a5421394762d745398b390196084c3a0833516b1093e20d851f14762d7438e8a730196088412744ed8062360a1f4c5011b050ca661082fc856f06a43d442679842099a0f2c3f303ca08342768cfa83cb16e40f287330a5a0dac19485bb0b5a1f7437b82b119260ada194c6530fba1d3428d41e58e6614b41c287330b6619f41fb8e8703ca0fa42dd85ad06520fbc0d1823518fa088476a871886530ca45ea83e718fa397233ec7330cfa1ccc2d986530a3e180c7438b5b14762d7457384b7021608ac2dd851b8a361cea399c5b90e651d2e38e8a3b15ce012c3a5474d8b62243c386474b968a2d7430bc617169d1cce2d987328e772d943d947338e661cd626388088e67131c60b83fd09e6135c67d8a3b16ba2b9c5a28a7315e607c40658e6a87fb00fc36343f587ea0ff2398c7b3108a092c428472b8ca613d2300c601152e0f2c5a44709898e111a035c02d00d518061e383c91551147632285630a390fa65ff8bd507d1079630081e506aa04b41f746f38c7a22ac16288248de32f243a546878e12187a15bc855108a0adc421463d858239b223bcea3057e1cda00ec01d113d109613f863c80fb1a1c1a5401980fa02ac00c423982a60aba0ccc7db03321f9c11c87f280331d3c60b873b00fa0e1c00c42bd8de20af41e886f2874f16d47674199848e1f8a00cc199083616dc00c41999a4a1b8c1d381990afa16dc14943a783321b6439585b719be0e9c23b8ec5187e01a439f43a78e5601f40cc85b70db2337c2be874d05060e9c462842483331ccc14b872b09ea01f439885b105c633ec48782c7007236bc75b885b03311cc639887508e67349436c8cdf07ee1d442d8872b0e760dac27a86d919be0fdc03280391b5e233c5e08bc30e6a148c39947518532023c374474f806e3b1408c474d9c22374207ec0fd01f206923a5cbd705a51cee03e873b00311d2615f883a803300e439580188e8f1fdc083882c82ef0b340bb4745817a15421fec3fd0fed04ee083813a8e773b1401c873a8e8706ec5a9473182921fc41238e868e5f1cc43978247101d1cb610c872c8e8316340b18e3883332154421884f0332204a212c8691081006600c8ec5084a3ac239fc8cb1096091c44f47318e6220a239ec55d0242386239dc4170aa118f631e834e8d230d2c348834e8dc31b841a74739876a2ee239bcd0710611cd65e081f315fd1cce42f8861190e1f82398c80f04722072397c80f047a2062396c1e307f51cae329807c8b9b071c2e68d52862b12a418a44ab896e12aa0c4c2bb03110fe60d983f88c630f2c31847298062350a05fc0bf18f90efe01683be88b70b1422d47278362370a32fc4bf0cbd189615d8624821707d4085470987821c2230fc7270c3e2342393cb9917360f445614709878e1c2228dc51b0476091443341038a72040a392c14319d51c7e4118d1f11551bce1dc86f3172d173e58b8a5717822e6c2e78afe849f23741278b0e84271c7c1098b5c8e470884733472187e63a9a38ecae703e228ea387c70f109e1b9c42246538e3a194a38fcb4514e62d745a684bf0062143c35e8d7c8e3b1b8c718471b9026215416188448e332cf40fb8a388c27012c26986128e2b1c5441a471784be0e8413045ef91c620c445285ef1062324444946d78dae238a095c12b07d91c5641088370746207a389c8e9106a17b444b46f1989a1bc462d82bc8e230fcc3fa88b70fde20aa081c5370205016602c81e88bbb177461344b98972153a387c855109e112440943a7874e01a2386c8130fbe215414d884e86f70dec6d0454f83ea153a385c49f18c90de65b88c0286a70d4c1508c4906f11a6e34d87c6846f33bc11b46e188ae1b82384c61f15b91c1e0388dd0827b06cc09e47059156150c45446d791261b5c44247038fd61fa41d187fe8e0301640f246ff837605fa37ec0431cd11be606c80d303491bde4228c9d109d1bd606889f48de70f3c15e46f1857a0f4c62646ef91c623a471788008ddb006c5f146eb8aba019a36ec1b3138910be0db842f0b42304236bc3a311c11b163f583a30fd11a6e3d687cd0f4e333c3e54691884e36ca343cdb308ba0d3a31ec9c1069518c61e983d11731187e1e483cb078a2e722bac0310a4e15d2202c405021a04ea08bc11703a9187662b87d90fed15960fb85648c2f0344735460589a6149c2b245e38a4a2dba2edc4bf16e20c922c8c4db046d15d62688564800f08b400345658976368a2acc4bb1be915460e080e08a9f) (ReplayFast.packedGroup 6 0x124435784e303de00623cac6e315be149c25d8223151a309c35a8be917ba0844543879383f60062207c40f07dd1e263768de8833b06840ce817e8f03011c25945678ace16bc6c247639aae0fba3abc523096e084a33ec295053207e433e465f8cbe0a24052819a8e9302b413f472980420a62061c40318ba030a363c1f11cd51b060fe84468d03130c6b843e189ea20240c04037806e2f62101c203003103b6340819701da0f822fcc52311b5166e5908503146e2ccc2cd8ca7166212dc2fc8b2b182e37240f78ae50a46134c025810b1a1208b43588b090baa088c6b28a6c8bf32ccc2cd8ca71662140c51b8517805a145a2cdc503146e2ccc2cd8b25044e29b42fc8b31040e088460b8b091656021c065842a8bf32ccc25b859b164a089c5368503146e2a4c01580cb0a2e148c595854f1b922b922cdc503146e2ccc2cd803f0d7a2cc425b85f91656372457282230a46084c58446bd840e1b1a2fccb330a0628dc549802b0a2d166e5498503146e2ccc536815d008e2cac25f83250c92177c065809a8acb12fc19445178a4612dc2b28491065111f6102802088c31d5c36044558d4e340c38b44538ade165c637442185fa0c943c04397806600c4532409d813a16bc2d5841a813b30f43b1874905a216140ad8789133a2d744cd8b4516b612fc3c980ad14e600c435e8467169a2d640c28c4108c22d542cd82e70e521e5431f86490c8a190c5878b4f0bfa177c34b8c1f1b66027404d845308aa144c288835b001a11f421084950a2e2d2c34e839707ba17e23cac4bf0f291e4e05687928f2b148447c47938b56023c1688467179a38ec1f64789815a0b442d78467179a06142d583f707da1dce0218d2e8d7b022468686bd19311d8e05683ab1a7e30f23a4c749187915a670784070ad11d262d585ad1da50eae16883aa8967081c259473b9d7a0bfa387c4a3093e372a381c52106511bf62998bc919d9192e2bd880880cf101c0d9855b00cd0fe609083f88233194c7518e5919661cda079c01901bd03c63258043038232ac6b0811901e603c405d828918c207a2325c5b7052d18a600c864a809f135402744b1898612c22cdcb43168e2d5c1d78b5889cf15dc29584f4896707f410481808883163428944358ade12ca1d5c4670309070e18883ee83071f9474787a682f720cc3d6824b1049037670183aa80d31dcc0fb81f31435008605580df03860084055817b1bf601a406e8df3051e1bf42db818305563b520c1c1c303760084055817b1bf6060c21b806901ba0a3c6f986fd070e0dac75c85b70ca60aac387843482f7119c2cf402181ba01a40e1817b0b6a02ac0dd8eb9056216dc3298e7514be30f4164836b016e02e40218047004a34bc010891107e610d2010c41300421d8a0e1c07f00d104966dc88b881bb01a405581c30516037c1c3807f0b6233ec20d80df06d6070406e8105059a010c37e86fb1a5e139c09286d70dde18a438141c380d207e414a80430cf901a6103806881c7070c05e838301c5108e05d844080d302ac034404f845a013c211412591061fe409287e880d337ec0348df9059a37ec0348df903763ae406f874305a20e1c6fd86ff086e37e415880df06d61c3c2cd47198f12240a387c6531cfa1b9c7574435886a1c622cdc7190ca610d673e8e410eaa189444740698b361e4c0cd8dfb00d207042db828b093616f42d88dd901be011c6fd82290e9233ec2348335086a14cc19c88cf0e1e2dea034c59b0f2607e4034828f118a037c0238229070e16ac06f8dfb0e760e043a4c34d1aba323c6d9473b86d610dc2348335086a14cc19c871f0e762324373889e80d3166c3c980df070e07e406f8047052a01a41b58cfb0de61cec38c406981be167c240819b0512167c46280df06d6194c22e853b07da01a43a487628b371e4c2cd828f0b6e037c1c382b101be011c1b5819b1bf616ac391853307da01a43b1c3f50e31166e06f83870b35173e03487188b371e4c02381f9018a088467d85cf0b3616c4467459b99f607e406f804706d6066c32982950b360a243ca86a705961d8a3cac2b1057a1c622cdc6530b351e4e2bc8e0b01bd1e4623381828f1f15f42d58556885712fc1df417588560afc0ba459b8b361d8a3c6c50101fd1e2e2538e728e331c6446447498e9239dc44f47498e9222ca3c4c87711611e1e5428af9077a2bc23c2ccc5179110ae7428824875729740f88b0281ff12f46c0409381fe024c21583aa8e0337ec24d8700856f069c15b4783807e073a3c0c03114051d7e3af81f703e6289a3bfc1d919ad1df625d82f88ef711ac237847111e51de660d82d28eef00f408c4775967a149c59b4459897611623b9ca4103e22bb23b8ca3f03ee2dda309c1f10c2511660168458842307cc108468787e61a1a3b7c56f1a791d0e05387428c27148c30944b3898612ca22cc4d308b11596016856482c31db40b1816114c11db654a8b3b02be29ba0efc1df050d1dae14a8bff07ed107e0ed841e83db107c0f64769802a364c2548d9482ab055421a4503840a00620bec50302f91d8e17085be8ec30804223475f94b207c4580475d819629e23adc85515d6213a3acc2e504611cce3998ab116e609b4591475783e607dc51647559156239c12088748ea706fc2328c388ea332d46f7473b80fe2402398c7310e761f2412387bc8e9f))))) (q (q (q (ReplayFast.packedGroup 6 0x60c41280630116223a031c0670ca602d4011805d1d6202444558183114e1f546d4821d04360ce40c1845d17921bf40e681cb1b56040465885ab024e100420b80630fe2106c56b40b580ba019c3298eb1012222ac0c188250fda39f40d9802310ce0b6c0f788a3087a051444f81090806314c350869d0d3e179430686630d4a05a40b38097039605d41fc887f0452083c10d81271d0639d41b58381113a02d4641822f01920712048c0670ca6008c02e8eb10122223c09e80a702961d0c0e58cab055504f602e8091111e161403387ed0ca639f40d98023114e209437987d50186228c19c816104aa2fe444f86a10a8e186c13a40c3889205142bf84750a4a164a048c06700ba1fb43298e7d0366229c061836b0a4a3a8c04888250faa112416c40c380ba04f43f6402380ce01743f686531d62008c053814b05a20b24455888f1c8e030c73e8ea3027b227c09bc4030c49030e0538b05016211940d180b9016e01cc37f85b50a8222a40ff83a310fd008e02e8825004622ac165888f00ce01743f686530b5e39f4045c0c3113d008e02e88250046112c44f40238116019c329805d01561fb475888a9026e39f409f80b1034602dc2008585113e008c12d81fe826f0ac409e408b80ba019c32988a70fda20940d382b1018a16d473e808b0faa053c0c6814102c205b43698509113e100c1eb83bf026d058645385250dba227a0a7cceb054617c429286df0b29022e2a3889e80bb019c329808b0eaa053c02e8e71036233d431c85c502c239f40b58e7882c3019c329814f01161d5467a86370bca01747388e79080a0194058408b80ce194c75881831cf6053c04581610c6e18e42f285c50be20afc6598e0700ca025c06f836b1d2e06da0b0c0670ca63ac40c18e551cf5022e02e80670ca6053c2d78e7d0116101c737405d80ce194c0b0805d036f16bc732405d82c2019c3298eb10306017473d41838376029c0a582d10f2101760338653029e017473c41618b6a058403386531cfa1d540a78183036e111473c414b829637ea0dbce470ca6172437384031d65060e2da816100ce194c73e8755029e060c120881b1c6621b20c1c0670ca616d40b08e7d0eaa053c41986531c66232a0b0c0670ca60b043aa414f8fca09043fe4067829e35dc2d688ab029e161412e8705184a1ef40b088a5036e060c3f88ccf104a019c43f855d0dd604840688e1882c316e46bb414f9aee053c0dc825d184a058411f87cd0ba618e42e2816b0f8108fe2d68d7682c335dc11f81610b5a21d212ec5b31aed019e2c2825d0562019c76a425d84ba160444782c900cd097661288a50f7a06dc671889e80cf1bec12e806682c308fc160842f10d9053e2dc8e8880cf35dc2dc80671d122292033cd770b6630940c185ad0a36101c13f88ab053620940a782c919aa32bc107816106d60dfc033427f83063094203827f0f9a389c3e0427f880e08fc43a8e2710d9058629684eb09d20fea033c6530a3607bc0c18e151c1e1a74306866302c22274455886700ce08bc0e28c8282c31aa431d85d30f9a08fc43a41358366100c23c412580420a4a08ec1610eda29d40ae8aa28153011c054411981761052054c0a901560dac68a811d07da04642db841a8233006408e80a901560dac68a806500e20fb41f88319094e0fcc08c8c35016e09fa08ec01900e607bc05486e3040a04742db8125026a15f426585370f1d04d63298ea301560fcc1f28eb3026a02741b68e271cf904d672c873717b2042454b8a61153215d455241258b6e194c055836b1a2a02a472c86e300ca02ec62785910e6e0fbc75983f30842042436d411d86d602ac00c8205023a345405486e300ca049405d8c4f181a16441f783f3023104960f780ab06d6345420d8cfb0ec629cc5a28ae716b600c4302411d803202ac1b58d151d0502a62818653023a02a439b411d8ca6396408e8ea3024a048c3718065084218dc2f281348843056c3298ea306d6286423b82d511bd02a61b581bb0ca602a40708c4f1cb20194092811d02463a8c1fa81b117fa179431b8cf317d60ac43aa8467179504762db83f70ca6329472c8065024a16c475988cf080a047467f43978ff63a543d343298f9221c411d885083eb0e5c57081f515be011c27141f588421b8c50a81f503de07c43848a8683eb1b8c50a8047158e2b8425f81f514ca032c26641f58652011c5638ae1097e0bf43218c1f03ea088c1138acd151a2af4280844106862b72194c047158e00b41cb41f58dc628545708047158e14941944045809612fc6f781f509a618fc6fe804511822f740d78e5119291b0626386c08c8312ec2664397872e28522eec0df0e9d13363a68dfc8843011c28f8ae1099a29941cb8a150052032c5638583151a088455e84cd14ca2b8425f8397142a032c28f84210c92190c2ef8c1f01360b142884583897e1772266c04715c2133456584ff072e285428f8583158d138e28b8ac6899b2b841cb8a150a3e0cec5638329897e00b4194850104462a321cbc397158e13341028aa8899b133437443978dc62b7c25d84e3159a2b842918641072e035c1118a8d184e1ad45f48bdd042201d454346418dc62b7c570852309c62b3425d82fd0652190c28084ff183e2a34565851104422af42c6833515b9138e57086e315be149c25d879514ca0e5c6d083290c82) (ReplayFast.packedGroup 6 0x72617984ff039226fc1a0894f081a02243308bf10bbe1ad42788d45126234a44ff41c9881a07145f885230c7e27fc2fa86e3126107162068bdf024d01e64e581c5126207245f7863f03b634a44df80790d1a253a0edc1c5126207245f786ad03b625fc26a89ff03bb12dc0178d5a83b707143c98930839311bc20e8d5512fe080c4ff4079838a24c4179847108de37140fa81c90c7e2fbc184841d1aaa01244bf89ff03fa01e20e4c03318050716238846f009a0c245f7863f0bea07244a781c505e50726238846f009a0c245f7863f0c9e196c17980290542276460181c883af11c42378ee083930ccc4df41c5868226fa0c1c2fd02fb303c206416d866e0bca0a5c05f062d04a6094841081d303a40e28653048e232a081c0ab01e503a6425886d038a03a416e82b1020631fc0ba4103817606ec2fb80a7029605f2074c86d039203a40fd85f681d307240fd886d0392076c0ec81eb00fe21b40e481db03b2077407480bb039a072c0fc841502da02ac05d81cd082a072c0cd8dfb0206107a0b6c57d0b6a104c5af81ed0446060c1d040e9838a0b744368653018a19bc0e481d103b20a540fe81fb01d233ec20d8c9d16722d6c113816c81d303a440341c9918a21b2074c88d01d224120e2c86d113e0714211412b883604aa0e2c89f0a062d7c11082e28373233c0fa41b78ca61b8c01084f4834f0ae439241838702174200fc81510ae211c04c885c802f0f3c0c140138026007c00b41978592310a0c9c1f902d104ee2a6854b023103fe10785a10d46074413e40dd8276032c15c8e06802f107c00b409988921292034c1ef065209245b3402f83de00640d380ff0062065c0db802f03e601a406e852307d2088450b4069805e07cc0d384bb036e065c07f803103de01a406e852305ce369c32486450c86287c2ef8699183e064c28884610b1a31c43af8a0d10f20cd4510402f836e065c07f81a7037228ac0348a29012e07bc173863f0c922f742ef809908c231c46918a1318a20054017809b001208ec12484ed04d2124451a81d704f22f3a04cc2e70c86307c32485df0c7e2f7401881ef04de307433c826b1426092411e8491146a2fec04c84a300122f4413c81d6837306dc514819701fe069c06e82e70c7e2fa433d8221146106de0cb81a701fe00c40fb80cb03e206e40fb81f1019606dc542806902ba2c0c30382e683732c0c17386490bbe357c1108ae2836f00c40f78c711606118417386490c86177c60f8d5f013635f45718af5044201a460e81630a4a1d7c19a8af6832f069c0f7819703ee07c430181b7150a010c6388461077634bc57c41b785ee04141e983c90f0e11840bb8afa832f069c0cb8603036e284c1e983c9077a1184529817714a106de0f7804318e211841dd8d2f14a1065e0d381ef03e6180c0cb8a0d008631c423083bb1a5e288a0cbc3d307920ef42308a2502ee288a07fc1a703de065c07f81b903e606dc50283d3007e348c23041b981fe069c0cb81ef141600fc69184611b8a0f4c50940ff81fe069e0f781a703ee07c460b8af0834f07bc0d381f3182e28720d3c1ef182e291a0cbc0ff034e01a40cb81b71416371450941b783e628146e28a0c834f069c0f982271409069e1138a0a832f03fc0f78197141600fc06e8d2308c2088c2c4878d1461065e07f84bb03e6319c5028643183e088c06e8c09142d03fe0f78a6703ee07c401f822715da2c0c691822308c22b8c2c485011b8a03fc54241938b1219e4288849509be15220bbc5371b0d05ae0fc870f039d04c65a08ca7121631c40f78043194e23f46e98b8d14862bbc2698b8f096e3424109810b0d662c4c1158615044601743ae825280d703d469d40398072011c555403980d6284401c817700e90396356807797d22f74108403980d6284454180e5157204c4556803900ae05dc03b413189a62aec29181f302d608b454582230ab2298a072c06b0dc62842035cabb00d6145c55c406b898e00b455d84bf12b62574192863f0c92190c07285d70bbe307c0c98a63019613c4257809b1afa357c0c68009010a020c5578a8b150601ac28281fd09b2069c1fd8a950a5e1af400881eb08c609e454781c90c962ad409885c718d217a40cb861b0c5a09dc15284fd08f5064e01f86bd1529063602586c683070f340fa4177808e2aac55d8183157205dc28b8a1082ef05dc00c847d1529060e3718a11098e2aec0238aab097e194c06280ab14c60efc0048e6b03e22a543b08a8282ef060c0bb8ab90e56081c54a418383062ae40bbc177142223f454a41838ae22a520bbcabb008e145c555416f8dc6037a0b6c36b0bb905ae6de810882d308541194153888615fc31a86bf186d02fe10a80bf055a054c0e5802503b61d620b3c10f0fa50586280856482af0b1404d414f808615cc6cf867c829b140409e41418c3e18c434383cf177904fe103814c827b14942b2413584ae09c2093c4bf1851042625d8d7a80bb0b7402e40c9888a04d205ac1ad056d02c60b9816e81230ac4154408b8dc21092033c3f30ed5018e22f80ad02ed008e033865300ba229c3f6802300c6022c45180ab0b5e2c1405883871156055c371857f104a1f5437981a7028a110c2f185928117018c01180670ca601744538eb10b5e064c05883870de61b8c102877480c7019c02e87ed0ca63ac473e80911156)) (q (ReplayFast.packedGroup 6 0x60c0db894b086a16144a681e1008e24f20f0c46d08d60f3c01984bf1d8106de03c8949036e24fc0f0893d079e024a0f0c34700a211c469589130666365c4a689410c9e076e32d840c836f060c03c894900a205b41dc83cf128a24f429b83e50d9a32320c1c94700f225241e2816d845e0d1a03cc34700f20cfc49e407980f20d1c02880330792251c0b6894b0b2e10d20b6c34709760cd44a681831281024e0ed8c6680f301e449e8033012502c609982fb0815024e1a383351282082c4a64079867e0d1a028c04700a1014e237846b026620440eb4051812601e40ff805100a624f44dc83d11b8a257a046c40d1361014e02881ff01260aa403c405183fe014c028802d04fe078419b808d13f2082c4e9408d80f2130417f86450d2e18fc5f8846d08d609d422689d70b1602344d682251315014e0ff81e1012601e449e89bd016226e2028c1ff03c2024c03c8053127a26f44dc805101633b9402fc33713610146029891f03fe26e4049893d00be01e41e883b712be01444da405380be07fc03c81b703d60f341dd816d125627a4028cce9006e014c02880b083d706dc0ff81eb047637144b4423b83fe27e40f08033041609f20f5c1b700f208ec0198275125e01e4019827500be07ac4fe820312fa00d413b89c90546094a13bc05f192d07ae01a8079006609d40f58c97139108ee0db823b1b8a25b211dc079098219b434b8d90836f01e402f81ff03c2024c4a6894912260f34338866d04fe1a4c0198bef17e210344a08075126a094c18d893f047614c44a5405f83fe01e402f81b704ee0a8405583cd0126253448986e31296148c00c81ef00f219c4156866d0d2a0c6c3578108855b024c03c89130dc608ec4a542a183c2024c4a480d7125506de02f81ff03c2024c03281b7127a257c06c80d3007a297c5fb41b7812601e40db82a105530f341dd816d129227a4152c03d1a5d0a8601681e100f209fc105827504fb0cdc4e94275898209f20dbc96d03c2024c4a6803d01a601940db89ed14be2f620dbc07913f20f3401684c10da9017e150806504ea194c0ff807900be26f44dc8995136e0f4401082a5137615ec0db42a58a4607dc42c42a38932300202fc02b00f204140b684c100ca11b417f863f17de17f40eb839900be27cc4e489ed13420f9409c802112fa14a422c89fc80bf01e426082ff0c8a1a5c0f0820b0cda27a44e989c700be27ba150c10503fe078403c827702da00cc13f80d7125e082c14dc337124509fe03c84c1012625344a4827d8e7619b213ac10503fe0784238846b0d0e09d41c088ec84ef0784049893d01ae247a13ac383116d09ae32980e904561c62108c02d00662452105c907081907fe0f0809300f20d0c19a894d127a250427f840d0cba2fc42e5863f0d6a3004499820b101a07fa105c093129a01e41dd81ff928a03dc6b68679127507860f08093068e07fc1a2839c83ff024c1a381e100f20c740ff8027180218fc5f8840d067a0c1a0ffc0931b8a0d1a0f0c079063a024c1a3836f03c207fc1ce866d0d2e19146008dc5004d07fe049834706de078418e807906763b9418341e1863a01e42c384bd01260d1c1e683d1073a009c6a4838f06760c1c2918eea812701e4049831d03c20dbc2c381ff047907860498079063a078411e820b05ea025c23682f707a60844134c427118d07860498079063a082c17a84bd08e2009c13481e10b122f84183861104d60d8a134c0f71ad9082e105823d808e0e72105c0310415024e049822f88e211ac464837d116d07261be88ea812701e40e4823d012608bc02389b8812708f4049807904d209d413b833f01ee09f419a89b084fb11c427f82a117e21ad46b68679134909de13a827707960cfc4af4277867e26da13ac4bd078e0cd41814269867e09a401883c70416279a134c9b7076226d2129c47108de386a11ec253047a11fc20d847f08d616ac471423d808e072403c8093097a26e40b68031041627a407b823d006227ec17e89d30c7e017c5f781d7138d0976236846b1ad2096e19588d684a7151c03c41c980f20f341db83d104a6072402389b484a70f0c1e681ed808e26da0e4c09300f210dc04b81c9008e26bc02f834c8393161c236846b008e257c07b8dc108a21a4c5f780f703da0134238846f1b2e0c3c4dd84d512e214ac36040938126011c4de409380f21304018809313e60f1c0f989d70392094c4e441c980f207244fe83c704ba37aa129c47106b622da049c0790982094c4e4825b13da0f9402f89d703e60f346a889f880bf0f941ad83170ef6024c243805e84b701e426083bb03e620344eb85cb066a19141f189f884a7096c4fe803100f213044fd844f13ae27b412989f907c6097631f8bef03ae1b8c497425388da11ac129425b806201e4260846d08d607ac4fd844f079a275c4f689f904a711fc21388d6847f076c60141c9878e072211ecde9125508ee237846b0ac61024339877c845f0f1c1bb41c988de11ac0e4421b8c8a057c1764211868e0c1c1ce84c107a607ca0ffc46d08d60f8c1e68ebe83e726346078de683db37a448f41eb9bd6076e24c8d54839314746f5416d879a0f4c4b44079940201e417981c913b20d6c238846b02da24c437189ff117a148c2dc88be82db0bcc03c81c913b20ccc4df816d129e032c0c6886f12fd05b60e4816d13b1) (q (ReplayFast.packedGroup 6 0x144264866b006d001601b8005008232340284005800a002c02f895e801701ac0058005136e0e7401b84711dce19d4326825312e2054407d89bb01ae365c48f40fb84a625c407d815180a2130c2b781fd101103ee129897108e226ec6cb8075123d01ae002839d006e017c07d83b9033d017e0058005136e0e7401b805f008a19d4326825312e201ac0b8891e80d70e74028847108de013469c830f1376133c261856f09de0e1420d405f820a263c07a81508017001401b800b075a0ecc07d805f008a01ac1a0819f868626e2005c00b00bf19dc32d86750c9a001401b8471001a0d041a2831d06de0cec45a8306801b35540db89ba8017001401b805108e211b42378ee7072a0e4c006800b092a124c187864f0cb60bac07d8d3f00be0e720c8cc9512a1054601b877701f700dc02bc95f0682009a002c47108da11bc02b83af02a20e541c9800501f50546238846f0cea172c326864505d20c242458dce80af00dc02b83b502a20bbc0afc34313dd054602b83b5077a054402286750c9a057a0a8c19103ae2fbc31f8def02a101ae01b836300d60dba0a8c03702a200f40cf834302f236fc1b1419f80a227dc4c984c30ade13da0a8c151006d06460c8803702a200dc01a819f19560d8a0cfc03701ae1e220c8c03707220d0c4954151804e0d0c4b4405780ae18fc5f785fd1dce057a02bc46d08de054402b4185891e0bfa0a8c6750c9a05440afcd5504a6057c371803712d60e3c4bd817181ae35e20afc25303ae245c48a8079194201420a8c6750c9a094c0eb82f700a2024c0a8815f125a245c261856f09b2202425984ee82bf024c33a864d04a601440af816d86d233c41c7415f8066024c33a864d04a600dc06b815f00ea25ea0afc25304060c044be4151925225e410189f081f7002c24785eb061100de01b80fb066a05c208dcd8d00a101b61e483c112d100de0b6811b08ae00dc08d80fb08e211b40e44037806e046c07d847108da0df42328838806f046c07d80510b4611c42368191031600dc2ce837d08b623da01bc0fb023611fc0af806d006e05444b1898d17e218fc346896c82a301b401b815d079226aa08dc46d08d6235c0a8811b08d623240c2845d0b4606440c5846b08b6238a0c2c18508e203ec1bf88fa830b061407d847108d60e0445e418580da0bdc07d838b06560d320a8c4b502a201b417b846d08d6096c1a6415188d611c423688f502a2057c0cf80fb066a05fc0de88ad10060614158806d032a23b40e1896907821c9a0e1c46b08e223b40868802833f11b4235847111ea01b417b81c282bf067c0af806d05ee01fc0e1c45f0699067e0cf83a4837f2f94022419f81f612040b8c15f02db01b417b834c82bf01441d3825c81f701b418e84bf02be03ec01380370062014460189fb0c7e0c1c2fe817106c601140b6417181f636dc013416d8cfe0bd20afc06d05ee0d3a07dc03700da00c4236846b063a03ec1b783cf04360c0207dc06d063a12fc0af82f5006e11b407d82ef079207cc134830681f70c7407d838f02da0bc4028815f05ea01b429b82f707ca359c1a5416d806e01b4018823e81f701440af82f500da130c07d83c905de15bc2cb8d4c81f70144261815f05ea00dc036831d097e14dc238846d03e60c1c3728d6701f60e7c19683fb08a6135c1f7415f806e01b41de8ee70b961914173831c80db08f4238846f08d601b4469837d117101b6036804712be00dc0b6817102be26e20b8c23d08e211b40b8837d08ae22ea0b8c16d08d6011c036836512bd05b625a823d00da11c42368171037e05fc0a8816c82e301b40cf805108e211b423588d7117a0d9c0a884cb065e070c2b5841a82db0df445d415f82be046e238846d08d620ac4188dd7105d01b6028806d1a7e0e72036c03700da11b4237846b02da076c1ad835d008607ac46b88d30626055407b83e702e2046a0f5c0430906199a0edc47108da11ac45d8457117905b601b805100da34fc01b89bd08e211ac1a6835b117a16e41c388bf0f7e148c06589bb0a62247a036c05100da34fc4d7406d80da05b20dbc25303ae25c4101891e80db0144077806d1866247a036c051005201340eb86550bae032c6d6806c82db03bc0b689bd137635545f786ad09a226ec0288dcd03b905b607789bb1aaa2fbc35684d1123e34244de40ef9a7e014203ccd5503ae24b201bc05100f224cc01b8d3f127900de0b6803700f224cc02883c1075e25244a28d2708be01fa02bc393072a123c00282fe808b14d40778304806f251c4a684bf00a20d1c01b843512960114489801903de148c02b8bed1aa9015e1a38947008a244c4a6805100f224cc01b84351296148c0e28941066a2524238893f0636015c1ad83b519d2194c4774045928e014403c8347006e10d44a5894d0a7e37bc022863f126a2fbc5f881d7081a24fc4378940806f16144a6834700a211b4237846b006e06dc2978537128a0e4c33b83270d0a25042268335129106de0288d87127100de4a68037068e0144236846f0a5e14dc29c8945126e0ed4077894907360cd433b81db128100de02880370ede252a01bc34708da11ac01b8945076a252423f845d11ad00de2c2894d097e01e4499805108da11ac6938d3308ba24fc4a48d550ca22fbc34b863f08a20c940ad80371225060e25d82fe80f30d1c02880791292) (ReplayFast.packedGroup 6 0x272005c0ad0755001606f80e1017a02a2001c6870c3e050400b8ad48003014401b800b0986000426b8003008231cc2b7839d001a13ba001c005006e000c177815f000a000c4f9800500060bbc25f8037066e274420684ff17e21ad4220822713550036295800a80070bdc005800100a2130c26b856f09de12cc28a4001800200dc1788341135e27241138003134e258401380348017002c0068047132900360058005133a002c1b0800b0002265c0068065001611c4236846b008a00bc106884d109e375c4244045806e00fc236846b027201844378155090a235a013c58d03c1003601b800d071e000c19b896b13aa00cc1a189fd13ee0f3c105400d806e001400682ef066e274401389f2801b0004006804512420e4448b81390006249c4378211122a0ef4491820b125d01160068793006e0da44be8337004e25ca006c03704460032013c5230389003601b800d0692262c19b8523038a260a006c03708da08b4006831d066e17344eb400d897601dc291807a8017014401b8227007e001429f85a70316065447e8d231ba607bc111800b125224b448e8053122e24644978177029e011c26985e10c1e1ab435a84b70a02148c4938915123e0934270850d077a03ac0198e1705860442005c03700a2088c01f8dd3000a002c00689f112f2262402289f2801b002c013803700a2088c01f8dd302ee00344bd805f12ed0036015804913fa27ac1de8ee70b960032024c05f0092261a02fc3bd1dd20c32024c4bb05ee11641098523063d002e01b8051044600fc6e9800b0092011c4c087571379015e25b810a809300dc4b8834106d1010600281ec804f00dc0288223007e374c0138003008225ac4a8895312da011625d85230425009e028800505de053c0134041806e000c022400b806e26ec1a0838e800b00dc028846f08d60014005803307920104024805700be24b4099803f1ba600bc205897b0d16012c6b7405f80ae00dc028803f040e348a02bc0411236001400583c9006611bc23580b080930104002800b079200cc0c180490c7e04cc48d8053806e014401f8dd30446245c48c8077125d0106028804111fa0d82024c00500160f24019846f08d636c40c14041806e353c00080411242014447e899680830004002800b079200cc237846b0266102c344864505fe12fc4e4400b800200dc020803700160e740248d4f123d012601b80490046088c39c4049800a04cc235803d8b7a1fea002c037000a00f402b40458682257a01ec005008a00dc0b9803d00a101160028051008a00f669f839d006e00f46978dbf136a263c0df808c808b011401b803d00a211c423581791a5e199c07789b5073a26e41ae83ad074e23b2022c001006e01064d7834105e100160018004806b0d0c4e34005800a000401b8051004e258401a80d901a633f4020837500da35cc1d4842907ce1be2020c03701a6036406b847108da038c45d80a501422fcc45b842900d900d6013803708d6010401a88c88083010448a802708e2011445b848100d901160008961004e0d6c4b1896d02fa17d2020c00112c2151401b4035868601b2002c001006e000c4b080350a8a000c4b383af00022584237846b042201044b5800509ae10244ac8561027d0106001891512ce0ebc4ac805108da11bc186863f17ba17f41ca804501ce25545e782790506064201ac00312ce0ebc0008961004e00dc028846f08d6194c06b8211122a001420489590ac200d44b584591baa254201ac4c31d9900363228300800b11b423786830d1217f432281850725000e6e2803680030144237800500820004006803500f22fbc31f800313ce249c4f58049061a01bc6d689668007000401a804100f22fbc31f800d006e000c177838f072201241868027078203dc69d836e8007000401a800300f1012601a800d00020f240298093125900d60008005006e11c4237803500be01ac4f5838f12d603dc07d83090092301c01240fb800201ac001838e80d7017c002806b05ea34c4013406b9aaa000e0068041006e0d0c19b800280bf00340008041006e017c17789f101260f3c0af405f801a000402883c9012623f44cf400d8002002c1ce89bb01f63552000c00b00be000404686590c9a0032000c03700be0cdc1a180410002000e5f7863f000601ac4e840038c9e196c238846d00061234190406b93ae274c25f83c105f1000601b805f066e11c4236846f03ae094c18482e90012000424582fd0c7e2fc41918923040625ca02fc31d0dc6002c1ce8391097e37fc0eb4041800a017c020803700d60cdc4e7406b800a017c00589b513da11c423784bf081a000c5f883090c7e28f202fc00b0082017c035891f03ae03ee327865b011b00dc19b808d137901ae02f8041001600dc0288337137a26c420686590c9a094c6aa897119e226ea02fc05f00a214dc03584bb09a235545f786ad006e01442aa87830ac207bc272406b808200dc035864f17de196c31f80fb02360a944b540fb88e211b4478848d097e0c8401b833713ad01ae020847108da11bc0eb830905d20024000804909160bf431f8bf1064601ac020829b006d01ae602803680bf132c028404180160e740208391005a017a020c06b17de18fc020406b80a2094c6aa816c8083002c1ce80371b8a009c019804080bf075c5f7863f00830bf425f831c8017)))) (q (q (ReplayFast.packedGroup 6 0x1c4c4704071803201bc23e4025804a08840308022804b006403781cd00e201cc06a80db042e046401280fd19fa14f2037c0b90aa615ac00c8205003202e430c80711a0a03dc00480190b6e01cc0118387042e01ba07bc5b701e32d7c01140b98b621e4c05c40ef870e33ea064c4450a8e0f5406440ed842a1b22075c5b70b6212c2073ca7102ba2cda061c5710186081c21d40e5914e0dc43de40e380fe187400040e1828606ac15f812104ae051c16f405180a206e206cc00301d1009e2c2802681af0b2c62140d38a8e043464d8cf4819b151c2c082bb19b9031e0c98ed481871e042dd8298817b16dc05cc8c5004502d63298199020e1cba058c6cf02cd02a63298148814b05ac0088768812706cc23c86ab034d010615c8040811f0b1412c408d83620b7a044c1ad018502160ac878481070704380408180120f24000405391ce1f34121887480931c5436b804900a501ee1c08db280f31804004407580fe06ec333406f9c7a0fd2036c3f708320022035c41b0011018617180558156015402f81871bf6126c05c80b700c20b842db84e7052e01ac01781e905061e2a035c0ab00aa017c6fd849b030e02dc030838705c216dc0e085b101e23a1c08a870c80c316c4148847d14b625bc1708e7280bf1c1c00c40558c52081406f40538fd622646678896800b0dac0558004809311cc2f686ee8083050c672403b81523462019c0510e8d00b63e588e5049622a2014c07f0faa0002013c5530a8e07d2004c00914761e4c016802716b62b9c269802904462d7458780e503b900a60138b5b15ce134c0178b4f0a4e29cc0148559168900b60048a3b0dc62d7473f802d14e60d0411383370686088c6e28b4516722c2c5ac80010b1a00cc1e7824e805b2d740238b45097e00c460186490c86177c60f803b161e088459c8041024e00b42888b4d16b20cd45a780cf02ad01060048a3b0dc639fa01dc643183e19242ef863f17d21272016c031180615943218501183e2c3c28882210b1a2ce2014c009147600ec0478bda804f002451d808f04121ba2004c05316b6009c5a280290d822b9c02581f116ba185c00482230dee2d7458785010052014c5ad86c111ba009c5a284bf005a00240e385cd0c162fa41a186470d6a2d6417f843f0a2500a60138b45005a002428f822316ba0584587402780a62d6c639800996ba29cc0328e8d00122d2c0238b45004e2c3c1108b3900a62d6c26b8029011e01046be809b169a058c6258b59062a0cd41a88b4f0a4a176a020c0290d71009e014805316b6160c6af851f0bb22fa4360867b15cd00260328e8d14e6017c5878221167201240208009067e2d3c1a98c2a801301340328e8d14e600a44cd8b4500aa12fc73583eb064a159404080850112020c0f7863f0c92124427c8b4d00122fbc2ef830b05020cd404d835102461b8405a815d004d012602680651d1a014c5ad808f0a3e01245a28e6b03de111c38e405f80ca3a34539805316b614040438055182e07bc0fe804f15cd0156539842b1689014e0298047168900265a28009097e2d72004ca3b011e194c06283bf001237f45ae871d088e145c5ad40538a2e2d72006c80504c1001e279878109dd00060038001153a003419f8a96801b2a9c0038001153a00341a18a60801b12fc0038001153a0cd454d8089001a1224507400d800e000454e8335153613fc03680310a461592003c047152e2a9c00381ef001a2a9428b8019141d0036263800703de1ba426381ef00a60f842d986c0800f2a5c55384bf000e29840068a0f01961d34735400d80da2a9c0038a6109ba145c50780610031001e02a8007152e2a8c5538001153a0cdc54d800d00d613fc54b84bf17ea11042c38a9500be07d2035c6bb0c8e1b8c2fa8a0e801b000454e8aa50a46145c0068a0f0d6e035c03a86af005e04242a28a9880ab001c54b8aa3154e01545528001153a0cdc54d84ff0dc6283c706858d044e2a5202acaa3000e2a5c55083c1154e12fc17c8643183e00360008a9d0a4601aa003c00106822a72000c001008e2a5a000caa70a4a0004530800704462a22003c00d141e2a9c25f85010a1e1ad45f48007154a15945f3822b045a01545404007954e140425f82f7000e1c0c5f3822b07b10036016814d154d00060008a0f019a01bc5528031001a2a645538379031a0d4461d8a80801b2a9c0008a0f009a0334018809705ee0dac25f8c03027a0fac1a7837b0c7e124421b8bef1b6a34da000c06f154a00c404b82f706d6255c55384bf019e160c5448da10aca0dec1bc8cbb0c7e1924248849709f613f41a8800901062fbc2ef8e010d22026c54c8a9f035a0a041ee800d07be0f6c000406f9d96190c60f8079154e01bc54a8c1d03ea2a9c17b8dcd000d01e650780cd03ee1902037cecb0c86307c25582211511001e54b852109ba2a04269800714c200bc2ac4007952e2a0429084dd044600bc0038a8880db1b8c552406b824e0cdc54d406183de011c54b8031154e2a940fd85f91501017e2b7805f0b321c2a02fc6810f021452029ca0f03e22a02028c10d021e1f5a024c4c51a8d01160cd812d025101067468a7316ba2d643a08b38806f233c440889104ae166a01ac4cb0a7216ac2aa4001800203b2013c0011999005e00080c6801b00042fd400b813a16c4005800d008619f2006cc3d0ada) (ReplayFast.packedGroup 6 0x763d688330486206a008c7ed0ffa092c3d340078006001c023802a800f001c17b8003003201cc055850b1be2081400885bd0aa21d140e085b70b6202dc00e805b0296129c045812a803b1c8420d8b4e8023001c001801d0032081405586e3018a29c45a8803109760bfc32485df1abe026c586815b044201fc008401d80320814039801d003e008c05d80750101007e20d866f004500763c980bc800f02ac003401181ce0002003c0df0007000c01285f7006d000e03f8035000e0e1c1b586530066005400880030046237c10a82470d4600040fc826680070dac0018437006a004431e86e68023001c1c388a5070e000c01a8469000e01fc0198015010a0e3400888ab113e100c064401585a61c7c01c4011800e1fb2001c0ab008e0d3400880ab004a37ec0cd8035000e000c0dd8a5f1c3e05fc68880b706621dcc3784003800e03c4110807b000600d400380371bc60052001c4cb003a013400f807b012a00742548011004a02ac6fd819b006a001c00181190042087c37e80548007007c03d8095003a004405580251bf600d4003804f024a000c14181e300b1000e0128007003a007c04a807b009e1ca409284a9002202ac0cd8035008e0e1c1b588c50bfe0a2410f8bc9000615ec022404f802200940558dfb006a001c02786fd00a2231402cc21f00ab1c8c19c4051808e001c01a8025018a13640f38c7f05a61c7c5fd811d00bd013e00880250156066c0038653050a0a1c6d581e3043e0a9c08e872e803f001c07840038202364c001801f0aee00ba026c4a9006a155a022c02f04cd008601081de803b004405580251bf600d400383fb003a14dc218807b0ef208a200ec011015601fc0128dfb006a001c023801d0452024416982af1962021415e80e90456011200ec0251bf600d40038221003a005638f8014803b01fc01a8007008e08541558cb1010a0af400e8044802b01fc003838700720d943ea838100e1004601280ab1bf600d40038047070e0dac32984a70942005402685050b7e15b42bc857716be00840e78bfb0022028c001871b005e007a026c0470699011601a8007008e0e1c329853b057a03a4465826b10f609043ea8827011222ba00ac4ad0942005408c8037800e008a00ac4a117f612840558035000e011c012804f039e0054169834d0a0a08a200ac015002212b42538025015637ec0cd821d0c122d7c6658262806b001c0118051006a152c2a68037000e04ec5af804d052500d60288007006e0a6414a8035004a01140cd8e52808b02840288037006a00940fc865e806f00dc04e80070ca601fc07180290e7e000412380b0806f16ac02886531da600940288047070e08340e5806d008a00dc43784db0622165c62a84cb0a6e0fec1a682230a0d00de1c3841b006d01160128044806f00941f780371c7901460038051187a00941b5805905620154037407180fe02ac023836b0dce327416a843707e61c4431c834d193e0362037c029193a16ac67c4059987a01bc028800706d6194c2cf843700fe016407180290002091c37380b518fe0ad2037c06f004a008404e8007008e194c055834d01c601fc014824101d201e42d58d4a80df0cd42cf82b1004a00842d5809d00a2001c1c3836b005201ae67d8c9c80a30e1c005805100b3001c01280558b561ca2028c07f06ca000201bc0a10335001e03080250156066c2db838700aa0b1c003872100d5001e48785b1038200940cd8dfb1bb200dc003838706d6136c106875a806f001c01781ef0382009402a8061044e066c6fd849b01060a1402c849f09520b1c0f281ce800f16dc32984f5098e194c402800701d61364012835f0b62018402a890f058e098403f8051006d017e59e8a3914de2cd43a8809a80af20043eb87ed01321fea027c1bb14be029c0d0817e809b1cb4462404b80861502015c02b0dc6290c5a08207009d00ae296890b00de29e4015822b171a013402f80570e72086410b8b41044208140fc8b6314862bbc66b80cb009601f43a487af04a101be111804d0e7200aa02bc04d0db221440fb8a428057242c5c7805703de2e3402f802b05ba2d0410281f905220a2c5218aef00de2c4c1118a7901961eac3e887b91c2a16f43e7406f849a01dc307402b80ae2e3c5c6802b16c6089c1108a7916262d0410281f9148601bc577402b80ae2e345c784b712162d0410281f914862bbc0388abf0056021c1118b1300ee140411686b510d60b04286408794862e345c784b7121629e4065854e80e3290c4858b8d1b8a04c453c8b1f1722032c25c4057809a0d540178096809b017c02b804d010e01a4038408780ae16ec0114071960e1eca026c04d040a2d02026c04d040e2d02026c05700462e3452181ef17022e3c2198c7514f21ab43588dc517de17542db85bd157e34e470e804c80af08ac5a08b8f00e2081c10281f9171a242c521805715dd01c604380d5171a14b403840d59682013e0618b91194e2afc1fe8a79171e09b41378b2716c60294110804f1625025e4858850809b2e04521804d085a2e2a043c0191485017e02f8e7480e3242c0fb885080bf017c5a0406f8196184a027caef0a02021c107809701e6032c0f8804f045a2e0439c87b0804b00941f9806f0dc6006423e857d01dd009603885b7004a035411a802281b71fb472a87d680e30e1c038806a8173)) (q (ReplayFast.packedGroup 6 0x330444a801b197a16c4473801d0b7a243c46f8d190bda20ca00ec85109ea00bc3e4801d059a20cc0d48189119500762de82290716346401f8dc51ba60294399401b802a229c00d85b111cd006e00a88a7001a21440348cc1112a0aec00a88a7001a21440348cc1112a083c2db88e50f92007c31685c50036033c00e401f992231dc419806311b1006e00a88a70b6e23942e285f1003600762de88df1c1e1ff200dc015114e00344288069198222543e4801b10660b3400c80ad04c9006e0a1880b0b7a237a00ac2dd00220b7400e801f0e62006c02e8015042a331c02887cd19e618e433285f10c6e18843db8cbf03de008412a819701da05ec04787c480431f243df85190e7208ac3618e810f8607440e98231015e068c1ab840f1a31005600e801f0f920b7439881ef00ba08ac3dd82b3002a32f466387bf0f6e146412b82df004218dc31c86330c4219943138e4d0b8600440908e81028e074c0c7802a803f0b740d88010802b007416e820f003e0054008402185ba095c159801d00420b7c3e686330016189c334817a802b1edc3dd82dd03620054010804a803f017416e801b00661cc200ec01b05ba1cc402e81b50496011c00e801f041e00c4019c28f191100c616e8887004200cc473402184ae0acc5e98cf2803f0b74023801d0566092c0da873103de01741158cbd198e22fc44380b304ae007c419800b11ce1604679855f0c6e18e431988170c42199431385a50b8638a400880311d01006e16e873100ba006c0ec816900ba0b74398801b03b20084125802d009a239c01b812f11aa1b441ff8010806f0b7401081b504960134473801d05660b7c319862700ba1cc400d81d904aa00dc714404d85ba008400e805d0e62006c0ec824b005a002c0bd80110286041c617816511aa032c0978cb30d4e0fcc5ff401b8042092c0da82dd005a1cc40f7805d0456221c026801d0566095c1d182df11ce18dc319800b006a1884313817b1a2e3934334801b03a6083c39c8b1a809b0084023c24b00ba011c02882c111cd008616e802d00ba008402887cd058201340cb80ed02f61f140a98e54809b0b7402e87310042064c16e802d009e017401080510f9a01340008a5b167e0b240bd810f1d3901461658c9280430b7402780210067002c019404f85ba1cc402e803d1911013616e802d0086041402e804d04961edc027825501ea338417282151d4208c40bd81d11caa346c752404f8f6e017402787ad0016065c010404f85ba00b402e81ab1caa18dc30d804f0f7603b406b87c50be61f32027c2bf0269013616e810500ba1f2444381b500a2013402382df003a18dc12b804e80a3010c02e80f519c20b9463e404f8c3609c2026c2b10566310c44a402594d6032c519401b84aa092c44382dd005a017429982bf1caa011c31b801d04c2097c31081431c9a12a400d80f9004a235418c83f0808f0b74125805d008e23640ac8d0b11ce00440698e9c808f0b74023817b028a092c02682cb11ce110c1c48010809b0b7402e80bf0e61011e750805c807b011c01187310f7a00f40c987ba808f003414687b300d233043dd804705760ae4025c7cd00161eb2023c00d0f6601a466087bb0f9213d42de87cb0f4e00343d980190f8e101c02387ad0d36024c16784370b3e159c3b8404780160b343e68b7f009100f616e805d05661cc40ec828f005a004404686370c66186c3138047007a050c3d6800b0f9a150c13940478362095409787c307fe156c21c826d1b1d00f614f8037841e08ca01ac00b001a004c01181930067007c0bd403183a600ae2e68358804b335c65e81d1041e18ac752401f8022005400e804502421d2c43f401d911e092c44a40158f6e1ef407087ba8027003401180130f0216b42d9852d0b720dac00e8c890d1e07640608237018e08cc025820f042a1a9c0338015015a339c0ce833f149e366c2e7401580ae02e42f780151c0a1f5200ec00d0f0216b42d985b90a5a0dac011829500da007c00e86d6803f31f410a81a103461ce463d401d852a1bbc76a802500d621fc1d188a8801b16ec006801f0b7a16dc015801d001a1f1c44288e1112600dc019402b801a3344015401f8b7a330400f401d807a00360188473071634642db801d19a2330401a87fd0ffe1fa43f586c504ae200400582cf0fae0ae447f800d164500d600e8cc119a216dc01884731a3200d40238889110e1edc2038e0f0d421a7c2f286a50092222c00580dd103d0126707869f0d7e1a8436584070576150c2c785230ad1011e01884731a3216dc00e8cd1198200d40908e150f96011441a800b0dde03344664045820e0ae400b4035912e385443e40318b6e00c400e8cbf0efe00dc01a803c806f002c2de86d6806b16f43e3888511262384019c29d106100c600e8cd7197e1dfc2398031072e00ca018c01d19ae074465f877f006200d43db81170b6e1f2a01ac01d0efe32fc66b81d1006211cc1b980338b6e07e42d8890f009100c63e48887112a048412b827b0c46179c01885b711c900c637a81d4803b00742d88052803b0074015c5bd003d007672f801d05160a4474c8543005600c443282430f6d00c670a811f06e61f02015c7c9110e3854068873c803b397c2398585121e007466785b710e61a6a012c7eb112e027c43e40218f6e1f2c3dd83a30f99007e46f8e9b0f8d) (q (ReplayFast.packedGroup 5 0x24243c98cd70015001e0558000800b00040018005004600340038dc701be195c1128008801b02ec0018cd70462002c1128908801332f4005400780020ac40028023001231fc0018c4f000e1fac3ef85c10fd2036c12b86370c661884313866901fe0102003c001000a008c05d8b05000200140118003189e31fc16982b10012002c65e822502de037c03285ab0002001c3298b61015232cc453400b800e000c329803b1ce900260038003189e20944098eab0b820b7c40f86370c42002463f882080131f5c090865304ae3a046f281d1106a16d466b8736800b00042de81c1000a001a000c0010b76000400980090b660a62004c0010012004c00c8c170301002600080090b5a002a004c0010026005439a800d0022000400a80230a5a0dac00487bd0f961e9c04c84070f5a3a8400740098002004c00680150836002474382450fe10046000801300221f1a00ac5b30001004642782451149003e3de87c71c921eea006c5b90001002e000801310aa22ac12287cc80030054006800f10fe0004016855d0f7a00440d781211c863a72000c00d002a0004447800f10fe1ef40088121001601140bd400b801a005400585b51149002e00680150002223c00588ab0f7a004400d8373026e3a72000c00d0e62008c00b8015042a00741008ea10faa0004021811301ea08e200ec01d001a008c65f801b002a28641c5875300510076006873103f2005e00687310046005c0c9800f001a1cc40118cd7002a005c447801b006a22ac43f889d0a3216042d488a10e2e095c74e85470ada166a00bc00d001e00540118cd7113a03943988017041a05a443f888f04ae16d41c586ed04be2c7200bc00d00460054007887f002e05a44478ce104ae007400680150e621ef46e282090049007600a800d001e21fc12b8731018600d42cd801f1155005e0068731001e007406180350022005c0068015115607d400fc5471d39007600680110002005e0868e9c801f003439880230066003400a80230e62076400b8ea1111e0b5c008800b115600b400d877f113a146407287670eca1ef400788a1025e3a746db810d004d005e00680230e6207643bf80150f7a05ec00e888f002205d43ea80170246228409784551b561ce41108038803b00340118731042a331a006c01b001a00743d985b710a616f40d2884f048620fc6608843003e002c42a80490fbd007e42788431026050c15c8c591095007600685b7003a0a5c00e801b049200f200ec01b049201a466087bb0b7a16c448787c70f9a1eb400e820f0c5e268a00ec90f0f5a16c43e685bd0f8e33043dd8cbd1a3217b200dc015114e003442885b700d2) (ReplayFast.packedGroup 0 0x1000600140f78102800b0004001800500c2008c05d800701be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20852 : (runProg 6 (evenMask 217) (s20852,get4 s20852 0) p20852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h28 h36 h76 h82 h86 h88 h90 h100 h102 h106 h118 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s20852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R Z6711 u118 118),Z1005,Z1005⟩,Z2254,Z3500⟩,⟨⟨Z194,(R (R (R Z5610 u36 36) u100 100) u106 106),Z194,Z194⟩,⟨(R Z1366 u28 28),(R Z7056 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u128 Z2494 128),Z3722⟩,⟨⟨(R u65 Z452 65),(R Z5839 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1737 u38 38),Z7392,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2707 49),(R Z4072 u76 76)⟩,⟨⟨Z720,Z6311,Z720,Z720⟩,⟨(R u102 Z2060 102),Z7734,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u63 Z3128 63),Z4636⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5128 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z6772,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,Z2301,Z3575⟩,⟨⟨(R u86 Z276 86),(R (R Z5711 u36 36) u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1469,(R Z7113 u28 28),Z1469,Z1469⟩,(R u113 Z2526 113),Z3760⟩,⟨⟨(R u15 Z518 15),Z5995,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1892 u38 38),(R Z7577 u28 28),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2871,Z4172⟩,⟨⟨(R u79 Z748 79),(R (R Z6487 u28 28) u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2125,Z7771,Z2125,Z2125⟩,(R u63 Z3237 63),Z4724⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5215 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1191 24),Z6836,(R u24 Z1191 24),(R u24 Z1191 24)⟩,Z2355,Z3633⟩,⟨⟨(R u79 Z343 79),(R (R Z5766 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1513 26),Z7131,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u49 Z2549 49),Z3829⟩,⟨⟨(R u15 Z620 15),Z6071,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u102 Z1963 102),(R Z7645 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2977,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R u79 Z792 79),Z6571,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2147,Z7847,Z2147,Z2147⟩,Z3317,(R (R (R Z4861 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5307,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6889 u28 28),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2384,Z3670⟩,⟨⟨(R Z403 u88 88),(R (R Z5784 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u128 Z1645 128),(R Z7172 u118 118),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2669,Z3879⟩,⟨⟨Z690,Z6135,Z690,Z690⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z7685 u28 28) u118 118),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,Z3071,Z4508⟩,⟨⟨Z960,Z6643,Z960,Z960⟩,Z2212,Z3412,(R Z4934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5043 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1012 82),Z6726,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R Z2263 u36 36),Z3519⟩,⟨⟨(R u1 Z201 1),(R (R Z5615 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z7070 u28 28),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R Z2502 u111 111),Z3729⟩,⟨⟨Z472,Z5855,Z472,Z472⟩,⟨(R Z1787 u36 36),Z7422,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2764,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u15 Z727 15),Z6331,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z2072 102),Z7747,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3195,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5145,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z6776,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,Z2328,Z3591⟩,⟨⟨(R u102 Z288 102),(R (R Z5715 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z7117 u28 28),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u113 Z2531 113),Z3764⟩,⟨⟨(R u79 Z551 79),Z6011,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1897,Z7592,Z1897,Z1897⟩,(R Z2880 u64 64),Z4188⟩,⟨⟨(R u15 Z760 15),Z6507,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2134 u106 106),Z7790,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R (R u63 Z3247 63) u64 64),(R Z4747 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5269 u36 36) u100 100),Z88,Z88⟩,⟨(R u24 Z1201 24),Z6851,(R u24 Z1201 24),(R u24 Z1201 24)⟩,Z2364,Z3641⟩,⟨⟨(R u24 Z359 24),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u86 Z1534 86),Z7144,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2575 113),Z3858⟩,⟨⟨Z643,Z6087,Z643,Z643⟩,⟨(R u102 Z1972 102),(R Z7651 u28 28),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2986,Z4452⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6595 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2151,Z3322,(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨Z158,(R Z5457 u106 106),Z158,Z158⟩,⟨(R u26 Z1294 26),Z6941,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R Z2397 u106 106),Z3690⟩,⟨⟨(R u1 Z411 1),(R (R Z5788 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7340 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2680,Z3886⟩,⟨⟨Z694,Z6155,Z694,Z694⟩,⟨(R (R Z2029 u111 111) u119 119),Z7700,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R Z966 u81 81),Z6659,(R Z966 u81 81),(R Z966 u81 81)⟩,(R (R Z2236 u111 111) u123 123),Z3445,(R (R (R Z4981 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5062,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),Z6737,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R Z2289 u100 100) u106 106),Z3546⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1438,Z7100,Z1438,Z1438⟩,(R u49 Z2514 49),Z3739⟩,⟨⟨Z481,Z5863,Z481,Z481⟩,⟨Z1808,Z7439,Z1808,Z1808⟩,(R (R Z2777 u22 22) u38 38),(R Z4120 u76 76)⟩,⟨⟨(R u15 Z734 15),Z6423,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2087,Z7753,Z2087,Z2087⟩,(R Z3200 u64 64),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5153 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6790,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R (R Z2344 u111 111) u125 125),Z3613⟩,⟨⟨(R u15 Z308 15),(R Z5734 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1500,Z7121,Z1500,Z1500⟩,(R u113 Z2537 113),Z3799⟩,⟨⟨Z574,Z6027,Z574,Z574⟩,⟨Z1923,Z7631,Z1923,Z1923⟩,(R u49 Z2920 49),Z4320⟩,⟨⟨(R u15 Z764 15),Z6539,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2139,(R Z7810 u118 118),Z2139,Z2139⟩,(R u128 (R u127 Z3294 127) 128),Z4769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5274 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1207 24),Z6871,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R Z2372 u38 38),Z3647⟩,⟨⟨(R u24 Z372 24),(R (R Z5774 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u86 Z1546 86),Z7159,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u49 Z2597 49),Z3864⟩,⟨⟨(R u79 Z648 79),Z6107,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1977,(R Z7670 u28 28),Z1977,Z1977⟩,(R Z3013 u90 90),Z4468⟩,⟨⟨Z917,Z6611,Z917,Z917⟩,Z2155,Z3352,Z4901⟩⟩,⟨⟨⟨Z173,(R (R Z5470 u36 36) u100 100),Z173,Z173⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),(R Z6975 u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,(R u63 (R u15 Z2421 15) 63),Z3696⟩,⟨⟨(R u65 Z434 65),(R Z5821 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7359,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2696 u100 100),Z3992⟩,⟨⟨Z704,Z6255,Z704,Z704⟩,⟨Z2040,(R Z7716 u118 118),Z2040,Z2040⟩,Z3112,(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R u24 Z976 24),Z6679,(R u24 Z976 24),(R u24 Z976 24)⟩,(R (R Z2241 u111 111) u123 123),Z3456,(R Z5008 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5091,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),(R Z6767 u28 28),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R (R Z2293 u76 76) u100 100),Z3563⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5671 u36 36) u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z7109 u28 28),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,(R u49 Z2521 49),Z3746⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z5971,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1814 u100 100),Z7485,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z2814 63),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u79 Z742 79),(R Z6467 u28 28),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2108,Z7759,Z2108,Z2108⟩,(R u128 Z3216 128),Z4708⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5167,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z1187 24),(R Z6818 u28 28),(R u24 Z1187 24),(R u24 Z1187 24)⟩,Z2349,Z3618⟩,⟨⟨(R u79 Z331 79),(R (R Z5762 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1506 26),Z7125,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u49 Z2543 49),Z3813⟩,⟨⟨(R Z588 u28 28),(R Z6055 u28 28),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u102 Z1955 102),(R Z7638 u28 28),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u113 Z2947 113),Z4352⟩,⟨⟨(R u15 Z768 15),Z6555,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2143,Z7836,Z2143,Z2143⟩,(R u128 (R u127 Z3298 127) 128),Z4835⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5295 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1261,Z6878,Z1261,Z1261⟩,Z2377,Z3663⟩,⟨⟨Z394,(R (R Z5780 u36 36) u100 100),Z394,Z394⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7165 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2624 113),Z3874⟩,⟨⟨(R u79 Z660 79),(R Z6123 u28 28),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2003,(R Z7678 u28 28),Z2003,Z2003⟩,(R (R Z3017 u90 90) u106 106),Z4492⟩,⟨⟨Z948,Z6627,Z948,Z948⟩,Z2189,Z3372,(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5491 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1341,Z6994,Z1341,Z1341⟩,(R Z2477 u64 64),Z3703⟩,⟨⟨(R u65 Z446 65),Z5834,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7385,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2700,Z4032⟩,⟨⟨Z715,Z6275,Z715,Z715⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7725 u118 118),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u128 Z3116 128),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R u82 Z998 82),(R Z6695 u118 118),(R u82 Z998 82),(R u82 Z998 82)⟩,Z2246,Z3463,(R (R (R Z5015 u36 36) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5032 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,Z6713,Z1006,Z1006⟩,Z2255,Z3501⟩,⟨⟨(R u1 Z195 1),(R (R Z5611 u36 36) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1369,Z7057,Z1369,Z1369⟩,Z2495,Z3725⟩,⟨⟨Z455,(R Z5847 u106 106),Z455,Z455⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7395 u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u49 Z2719 49),(R Z4076 u76 76)⟩,⟨⟨Z721,Z6319,Z721,Z721⟩,⟨Z2065,Z7740,Z2065,Z2065⟩,(R u63 Z3140 63),Z4640⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5137,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z6773,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,Z2318,Z3578⟩,⟨⟨Z284,(R (R Z5712 u36 36) u100 100),Z284,Z284⟩,⟨Z1470,(R Z7114 u28 28),Z1470,Z1470⟩,(R u113 Z2527 113),Z3761⟩,⟨⟨(R u15 Z519 15),Z5999,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1893 u38 38),Z7581,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u24 Z2872 24),Z4176⟩,⟨⟨(R u79 Z751 79),(R Z6491 u28 28),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2130 u106 106),Z7786,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3239 63),Z4728⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5248 u36 36) u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1192 24),Z6841,(R u24 Z1192 24),(R u24 Z1192 24)⟩,Z2358,Z3635⟩,⟨⟨(R u79 Z346 79),(R (R Z5767 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1516,Z7132,Z1516,Z1516⟩,(R u113 Z2569 113),Z3830⟩,⟨⟨(R u15 Z621 15),Z6075,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1965 102),(R Z7646 u28 28),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u26 Z2978 26),Z4440⟩,⟨⟨(R u79 Z793 79),Z6575,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2148,(R Z7848 u118 118),Z2148,Z2148⟩,Z3318,(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z5312,Z139,Z139⟩,⟨(R (R Z1285 u81 81) u90 90),Z6890,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u102 Z2388 102),Z3680⟩,⟨⟨(R Z404 u88 88),(R (R Z5785 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1653 u88 88) u95 95),Z7304,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,(R Z2670 u36 36),Z3880⟩,⟨⟨Z691,Z6139,Z691,Z691⟩,⟨(R Z2025 u111 111),Z7690,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3085,Z4512⟩,⟨⟨Z961,(R Z6647 u118 118),Z961,Z961⟩,Z2214,Z3433,(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5045 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,Z6728,Z1016,Z1016⟩,(R Z2264 u36 36),Z3524⟩,⟨⟨(R u1 Z212 1),(R (R Z5616 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1425,Z7071,Z1425,Z1425⟩,(R u49 Z2509 49),Z3732⟩,⟨⟨(R u26 Z473 26),Z5856,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1788 u36 36),(R Z7426 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2774 u38 38),(R Z4100 u76 76)⟩,⟨⟨(R u15 Z730 15),(R Z6343 u118 118),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2081 u100 100),Z7749,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3196,(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5149 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z6777 u118 118),Z1129,Z1129⟩,Z2339,Z3593⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z5716 u36 36) u100 100),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1496 u95 95) u125 125),Z7118,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u113 Z2532 113),Z3765⟩,⟨⟨(R u79 Z555 79),Z6015,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1899 102),Z7596,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u128 Z2902 128),Z4208⟩,⟨⟨(R u15 Z761 15),Z6515,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,Z7804,Z2135,Z2135⟩,(R u128 (R u127 Z3291 127) 128),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1202 24),Z6858,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2367,Z3642⟩,⟨⟨(R u24 Z365 24),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u86 Z1535 86),Z7151,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 (R u82 Z2576 82) 113),Z3860⟩,⟨⟨(R u79 Z645 79),Z6091,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z7655 u28 28),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z2992,Z4456⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z6599,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,Z2152,Z3324,(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5461,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u26 Z1295 26),(R Z6959 u28 28),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u63 (R u15 Z2411 15) 63),Z3691⟩,⟨⟨(R u1 Z415 1),(R Z5818 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7341 u28 28) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2686,(R (R Z3934 u36 36) u100 100)⟩,⟨⟨Z695,Z6159,Z695,Z695⟩,⟨Z2030,Z7707,Z2030,Z2030⟩,(R u128 Z3109 128),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R Z967 u81 81),Z6663,(R Z967 u81 81),(R Z967 u81 81)⟩,(R Z2237 u111 111),Z3451,(R (R (R Z4992 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5063 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),Z6745,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R (R (R Z2290 u76 76) u100 100) u106 106),Z3547⟩,⟨⟨(R u65 Z238 65),(R (R Z5668 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z7106,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u49 Z2515 49),Z3742⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5955,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1809,Z7446,Z1809,Z1809⟩,(R (R Z2778 u22 22) u38 38),Z4132⟩,⟨⟨(R u15 Z735 15),Z6435,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2104,Z7754,Z2104,Z2104⟩,(R Z3201 u64 64),Z4676⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5154 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z6806 u28 28),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R (R Z2345 u111 111) u125 125),Z3614⟩,⟨⟨(R u15 Z309 15),(R Z5735 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1501 26),Z7122,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 (R Z2540 u81 81) 113),Z3800⟩,⟨⟨Z580,Z6031,Z580,Z580⟩,⟨(R u102 Z1951 102),(R Z7632 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u49 Z2921 49),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u15 Z765 15),Z6543,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2140,Z7814,Z2140,Z2140⟩,(R u128 (R u127 Z3295 127) 128),(R (R Z4774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5275 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z6875,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,(R Z2373 u38 38),Z3649⟩,⟨⟨Z383,(R (R Z5775 u36 36) u100 100),Z383,Z383⟩,⟨(R Z1549 u90 90),Z7162,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u49 Z2598 49),Z3866⟩,⟨⟨(R u79 Z656 79),Z6111,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1978,(R (R Z7671 u28 28) u118 118),Z1978,Z1978⟩,(R (R Z3014 u90 90) u106 106),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨Z940,Z6615,Z940,Z940⟩,Z2156,Z3353,(R Z4904 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z5471 u36 36) u100 100),Z179,Z179⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),(R Z6977 u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,Z2454,Z3697⟩,⟨⟨(R u65 Z437 65),Z5824,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7365,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2697 u100 100),Z4004⟩,⟨⟨Z708,Z6263,Z708,Z708⟩,⟨Z2050,Z7717,Z2050,Z2050⟩,Z3113,(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R u24 Z977 24),(R Z6683 u118 118),(R u24 Z977 24),(R u24 Z977 24)⟩,Z2242,Z3458,(R Z5009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5092 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),Z6768,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R (R (R Z2294 u76 76) u100 100) u106 106),Z3566⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5700,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1447,(R Z7110 u28 28),Z1447,Z1447⟩,(R u49 Z2522 49),Z3756⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5983 u28 28),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1815 u100 100),(R Z7569 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z2815 63),Z4160⟩,⟨⟨(R u79 Z743 79),(R Z6473 u28 28),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2109,Z7762,Z2109,Z2109⟩,(R u128 Z3219 128),Z4712⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5175 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1188 24),(R Z6824 u28 28),(R u24 Z1188 24),(R u24 Z1188 24)⟩,Z2351,Z3619⟩,⟨⟨(R u79 Z334 79),(R (R Z5763 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1507 26),(R Z7126 u118 118),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u49 Z2544 49),Z3816⟩,⟨⟨(R Z589 u28 28),Z6059,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u102 Z1957 102),(R Z7639 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u113 Z2958 113),Z4360⟩,⟨⟨(R u79 Z786 79),Z6559,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2144,Z7839,Z2144,Z2144⟩,(R u128 (R u127 Z3299 127) 128),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5296 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,Z6880,Z1273,Z1273⟩,Z2378,Z3665⟩,⟨⟨Z397,(R (R Z5781 u36 36) u100 100),Z397,Z397⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7166,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2636 113),Z3875⟩,⟨⟨Z671,Z6125,Z671,Z671⟩,⟨Z2004,(R Z7679 u28 28),Z2004,Z2004⟩,(R u63 Z3024 63),Z4496⟩,⟨⟨Z949,Z6631,Z949,Z949⟩,Z2191,Z3375,(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5493 u106 106),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1362 u28 28),Z7004,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2478 u64 64),Z3708⟩,⟨⟨(R u65 Z447 65),Z5835,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7389,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u49 Z2701 49),Z4040⟩,⟨⟨Z716,Z6283,Z716,Z716⟩,⟨(R (R Z2056 u36 36) u38 38),Z7726,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3117,(R Z4624 u106 106)⟩,⟨⟨(R u82 Z999 82),Z6699,(R u82 Z999 82),(R u82 Z999 82)⟩,Z2248,Z3465,(R (R (R Z5017 u36 36) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5033 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1010 82),Z6715,(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z2258,Z3505⟩,⟨⟨(R u1 Z199 1),(R (R Z5613 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1390 u95 95) u123 123),Z7065,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u128 Z2497 128),Z3726⟩,⟨⟨Z459,(R Z5848 u106 106),Z459,Z459⟩,⟨Z1783,Z7396,Z1783,Z1783⟩,(R u113 Z2745 113),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨Z722,Z6323,Z722,Z722⟩,⟨(R u102 Z2070 102),Z7743,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3177,Z4648⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5138 u36 36) u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 Z1110 86),Z6774,(R u86 Z1110 86),(R u86 Z1110 86)⟩,Z2319,Z3579⟩,⟨⟨(R u86 Z285 86),(R (R Z5713 u36 36) u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1471,(R Z7115 u28 28),Z1471,Z1471⟩,(R u113 Z2528 113),Z3762⟩,⟨⟨(R u15 Z531 15),Z6003,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1894 u38 38),Z7587,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u24 Z2875 24),Z4180⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z6495,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z2131 u106 106),Z7788,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3241 63),Z4732⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5258 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1199 24),Z6844,(R u24 Z1199 24),(R u24 Z1199 24)⟩,Z2360,Z3637⟩,⟨⟨Z353,(R (R (R Z5768 u36 36) u100 100) u106 106),Z353,Z353⟩,⟨(R u26 Z1519 26),Z7133,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2570 113),Z3847⟩,⟨⟨(R u15 Z622 15),Z6079,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1968 102),(R Z7647 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u26 Z2981 26),(R Z4444 u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6579,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2149,Z3320,(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5433 u36 36) u100 100),Z141,Z141⟩,⟨(R (R Z1286 u81 81) u90 90),Z6900,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u102 Z2389 102),Z3686⟩,⟨⟨(R Z405 u88 88),(R (R Z5786 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1659,Z7331,Z1659,Z1659⟩,(R Z2671 u36 36),Z3881⟩,⟨⟨Z692,Z6143,Z692,Z692⟩,⟨(R (R Z2027 u111 111) u119 119),Z7692,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4513 u36 36) u100 100)⟩,⟨⟨(R Z964 u81 81),Z6651,(R Z964 u81 81),(R Z964 u81 81)⟩,Z2217,Z3434,(R (R (R Z4956 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5052 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1021 u88 88),Z6732,(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R Z2267 u36 36),Z3536⟩,⟨⟨(R u1 Z213 1),(R Z5634 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1427,Z7081,Z1427,Z1427⟩,(R u49 Z2510 49),Z3733⟩,⟨⟨(R u26 Z475 26),Z5858,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1789 u36 36),(R Z7427 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2775 u22 22),(R Z4108 u76 76)⟩,⟨⟨(R u15 Z731 15),Z6347,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2083,Z7751,Z2083,Z2083⟩,Z3197,(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1130 24),Z6778,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R (R Z2342 u111 111) u125 125),Z3595⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5728,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1497 u95 95) u125 125),Z7119,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u113 Z2534 113),Z3793⟩,⟨⟨(R u79 Z556 79),Z6019,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1900 102),Z7617,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R (R Z2908 u88 88) u118 118) u119 119),Z4240⟩,⟨⟨(R u15 Z762 15),(R Z6527 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2137,Z7807,Z2137,Z2137⟩,(R u128 (R u127 Z3292 127) 128),(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5272 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z6869,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,(R Z2369 u38 38),Z3644⟩,⟨⟨Z366,(R (R (R Z5772 u36 36) u100 100) u106 106),Z366,Z366⟩,⟨(R u86 Z1540 86),Z7157,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u113 (R u82 Z2577 82) 113),Z3861⟩,⟨⟨(R u79 Z646 79),(R Z6095 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7662 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3002,Z4460⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z6603,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,Z2153,Z3326,(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1298 26),Z6970,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3692⟩,⟨⟨(R u1 Z424 1),(R Z5819 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7350,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2691,(R Z3976 u76 76)⟩,⟨⟨Z697,(R Z6163 u118 118),Z697,Z697⟩,⟨Z2038,Z7713,Z2038,Z2038⟩,(R u128 Z3110 128),(R (R (R Z4564 u36 36) u100 100) u106 106)⟩,⟨⟨(R Z969 u81 81),(R Z6667 u118 118),(R Z969 u81 81),(R Z969 u81 81)⟩,(R (R Z2238 u111 111) u123 123),Z3452,(R (R (R Z5002 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5066 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1051 86),Z6747,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R (R Z2291 u76 76) u106 106),Z3551⟩,⟨⟨(R u65 Z239 65),(R (R Z5669 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7107 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u49 Z2518 49),Z3743⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5959,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1812 u100 100),(R Z7481 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R Z2779 u22 22) u38 38),Z4140⟩,⟨⟨(R u15 Z737 15),(R Z6455 u28 28),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2105,Z7755,Z2105,Z2105⟩,(R Z3203 u64 64),Z4680⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5155 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z6815,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R (R Z2347 u111 111) u125 125),Z3615⟩,⟨⟨(R u15 Z320 15),(R Z5737 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1503,Z7123,Z1503,Z1503⟩,Z2541,Z3810⟩,⟨⟨(R Z586 u28 28),Z6039,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u102 Z1952 102),(R Z7633 u28 28),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u49 Z2932 49),Z4340⟩,⟨⟨(R u15 Z766 15),Z6547,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2141,Z7822,Z2141,Z2141⟩,(R u128 (R u127 Z3296 127) 128),(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5276 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R Z6876 u118 118),Z1235,Z1235⟩,(R Z2374 u38 38),Z3651⟩,⟨⟨Z386,(R (R Z5776 u36 36) u100 100),Z386,Z386⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7163,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2610 49),Z3868⟩,⟨⟨(R u79 Z657 79),Z6119,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2001,(R Z7673 u28 28),Z2001,Z2001⟩,(R (R Z3015 u90 90) u106 106),Z4484⟩,⟨⟨Z941,Z6619,Z941,Z941⟩,Z2159,Z3357,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5472 u36 36) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 (R Z1313 u18 18) 26),(R Z6978 u28 28),(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,(R Z2475 u64 64),Z3699⟩,⟨⟨(R u65 Z440 65),Z5828,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7374,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2698 u100 100),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z710,Z6267,Z710,Z710⟩,⟨(R (R Z2051 u36 36) u38 38),Z7723,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u128 Z3114 128),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨Z980,Z6687,Z980,Z980⟩,Z2243,Z3460,(R (R (R Z5013 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),Z6769,(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2295,Z3572⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5709 u36 36) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1452,(R Z7111 u28 28),Z1452,Z1452⟩,(R u49 Z2524 49),Z3758⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z5987,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1817,(R Z7571 u28 28),Z1817,Z1817⟩,(R u63 Z2826 63),(R Z4164 u106 106)⟩,⟨⟨(R u79 Z744 79),(R Z6475 u28 28),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2121,Z7765,Z2121,Z2121⟩,Z3222,Z4716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5177 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1189 24),(R Z6826 u28 28),(R u24 Z1189 24),(R u24 Z1189 24)⟩,Z2352,Z3620⟩,⟨⟨(R u79 Z335 79),(R (R Z5764 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1510,Z7127,Z1510,Z1510⟩,(R u49 Z2546 49),Z3817⟩,⟨⟨(R Z590 u28 28),Z6063,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u102 Z1959 102),(R Z7640 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R Z2961 u123 123) u125 125),Z4368⟩,⟨⟨(R u79 Z787 79),(R Z6563 u118 118),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2145,Z7845,Z2145,Z2145⟩,(R u128 (R u127 Z3300 127) 128),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5297 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1274,(R Z6881 u118 118),Z1274,Z1274⟩,(R u102 Z2382 102),Z3666⟩,⟨⟨(R Z400 u88 88),(R (R Z5782 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1606,Z7169,Z1606,Z1606⟩,Z2647,Z3876⟩,⟨⟨Z688,Z6127,Z688,Z688⟩,⟨Z2010,(R (R Z7680 u28 28) u118 118),Z2010,Z2010⟩,(R u63 Z3025 63),Z4500⟩,⟨⟨Z950,Z6635,Z950,Z950⟩,Z2203,Z3378,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5588 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1363 u28 28),Z7011,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2479 u64 64),Z3710⟩,⟨⟨(R u65 Z449 65),Z5837,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7390 u118 118),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u49 Z2705 49),Z4048⟩,⟨⟨Z718,(R Z6287 u118 118),Z718,Z718⟩,⟨(R u102 Z2058 102),Z7729,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R Z3121 u123 123),Z4628⟩,⟨⟨(R u82 Z1000 82),(R Z6703 u118 118),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2249,Z3467,(R (R (R Z5018 u36 36) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5038 u76 76) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1011 82),Z6720,(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z2261,Z3517⟩,⟨⟨(R u1 Z200 1),(R (R Z5614 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1392 u95 95) u123 123),Z7067,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2498,Z3727⟩,⟨⟨(R u26 Z471 26),(R Z5851 u106 106),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1786 u36 36),(R Z7397 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R (R Z2750 u118 118) u119 119) u125 125),(R Z4092 u76 76)⟩,⟨⟨Z723,Z6327,Z723,Z723⟩,⟨(R u102 Z2071 102),Z7744,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3194,(R Z4652 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z5141 u106 106),Z35,Z35⟩,⟨(R u86 (R u82 Z1119 82) 86),Z6775,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,Z2326,Z3589⟩,⟨⟨(R u86 Z287 86),(R (R Z5714 u36 36) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1478,(R (R Z7116 u28 28) u118 118),Z1478,Z1478⟩,(R u113 Z2530 113),Z3763⟩,⟨⟨(R u79 Z550 79),Z6007,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1896 u38 38),Z7590,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u24 Z2878 24),Z4184⟩,⟨⟨(R u15 Z759 15),Z6499,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2133 u106 106),(R Z7789 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3242 63),(R (R (R Z4741 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5261 u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1200 24),Z6845,(R u24 Z1200 24),(R u24 Z1200 24)⟩,Z2361,Z3639⟩,⟨⟨(R u24 Z356 24),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u86 Z1528 86),Z7136,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u113 (R u82 Z2571 82) 113),Z3854⟩,⟨⟨(R u15 Z634 15),Z6083,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z7648 u28 28),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R u26 Z2984 26),Z4448⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6587,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2150,Z3321,(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨Z146,(R (R Z5454 u36 36) u100 100),Z146,Z146⟩,⟨(R Z1287 u81 81),Z6929,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u102 Z2394 102),Z3689⟩,⟨⟨Z406,(R (R Z5787 u36 36) u100 100),Z406,Z406⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7338 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2673 u36 36),Z3885⟩,⟨⟨Z693,Z6147,Z693,Z693⟩,⟨(R (R Z2028 u111 111) u119 119),Z7696,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,(R (R Z3096 u28 28) u64 64),(R (R Z4515 u36 36) u100 100)⟩,⟨⟨(R Z965 u81 81),Z6655,(R Z965 u81 81),(R Z965 u81 81)⟩,Z2230,Z3437,(R Z4963 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5058,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z6736 u28 28),Z1023,Z1023⟩,Z2274,Z3545⟩,⟨⟨(R u65 Z226 65),(R (R Z5653 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1429,Z7096,Z1429,Z1429⟩,(R u49 Z2511 49),Z3735⟩,⟨⟨(R u26 Z478 26),Z5859,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1791,(R Z7429 u28 28),Z1791,Z1791⟩,(R (R Z2776 u22 22) u38 38),(R Z4116 u76 76)⟩,⟨⟨(R u15 Z732 15),Z6411,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2084,(R Z7752 u118 118),Z2084,Z2084⟩,(R Z3199 u64 64),(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5152 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,Z6788,Z1155,Z1155⟩,(R Z2343 u111 111),Z3596⟩,⟨⟨Z300,(R Z5733 u106 106),Z300,Z300⟩,⟨(R (R Z1499 u95 95) u125 125),Z7120,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u113 Z2535 113),Z3794⟩,⟨⟨(R u79 Z557 79),(R Z6023 u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1911,Z7629,Z1911,Z1911⟩,Z2912,Z4252⟩,⟨⟨(R u15 Z763 15),Z6535,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2138,Z7809,Z2138,Z2138⟩,(R u128 (R u127 Z3293 127) 128),Z4767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5273 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z6870,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,(R Z2370 u38 38),Z3645⟩,⟨⟨(R u24 Z369 24),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u86 Z1541 86),Z7158,(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z2594,Z3863⟩,⟨⟨(R u79 Z647 79),Z6099,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z7668 u28 28),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,(R Z3012 u106 106),Z4464⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6607,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,Z2154,Z3351,Z4898⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5469 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u26 Z1307 26),(R Z6971 u28 28),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u63 (R u15 Z2420 15) 63),Z3694⟩,⟨⟨(R u1 Z426 1),(R Z5820 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7355,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2694 u100 100),Z3980⟩,⟨⟨Z702,Z6167,Z702,Z702⟩,⟨Z2039,Z7715,Z2039,Z2039⟩,Z3111,(R (R Z4568 u36 36) u100 100)⟩,⟨⟨Z970,Z6675,Z970,Z970⟩,(R (R Z2240 u111 111) u123 123),Z3454,(R (R Z5005 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1052 86),Z6764,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R (R (R Z2292 u76 76) u100 100) u106 106),Z3553⟩,⟨⟨Z247,(R (R Z5670 u36 36) u100 100),Z247,Z247⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z7108 u28 28),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u49 Z2520 49),Z3745⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z5967,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1813 u100 100),Z7482,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z2808 63),Z4144⟩,⟨⟨(R u15 Z741 15),(R Z6459 u28 28),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2107,Z7758,Z2107,Z2107⟩,(R u128 Z3215 128),Z4696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5156 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6817,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,Z2348,Z3616⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1504,Z7124,Z1504,Z1504⟩,(R u49 Z2542 49),Z3811⟩,⟨⟨Z587,Z6051,Z587,Z587⟩,⟨(R u102 Z1954 102),(R Z7636 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u113 Z2946 113),(R Z4344 u106 106)⟩,⟨⟨(R u15 Z767 15),Z6551,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2142,Z7833,Z2142,Z2142⟩,(R u128 (R u127 Z3297 127) 128),(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5294 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1236 26),Z6877,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u102 Z2376 102),Z3661⟩,⟨⟨Z392,(R (R Z5779 u36 36) u100 100),Z392,Z392⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7164,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2623 113),Z3873⟩,⟨⟨(R u79 Z659 79),(R Z6121 u28 28),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2002,(R Z7674 u28 28),Z2002,Z2002⟩,(R (R Z3016 u90 90) u106 106),(R Z4488 u106 106)⟩,⟨⟨Z943,(R Z6623 u118 118),Z943,Z943⟩,Z2162,Z3359,(R (R (R Z4911 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5490 u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),Z6987,(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,Z2476,Z3701⟩,⟨⟨(R u65 Z441 65),Z5831,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1712,Z7380,Z1712,Z1712⟩,(R Z2699 u100 100),(R Z4024 u106 106)⟩,⟨⟨Z714,Z6271,Z714,Z714⟩,⟨(R (R Z2052 u36 36) u38 38),Z7724,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u128 Z3115 128),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u24 Z989 24),Z6691,(R u24 Z989 24),(R u24 Z989 24)⟩,Z2245,Z3462,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5117 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u81 81),Z6771,(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2300,Z3574⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1468,(R Z7112 u28 28),Z1468,Z1468⟩,(R u113 Z2525 113),Z3759⟩,⟨⟨Z512,Z5991,Z512,Z512⟩,⟨Z1871,(R Z7573 u28 28),Z1871,Z1871⟩,Z2859,Z4168⟩,⟨⟨(R u79 Z747 79),(R Z6483 u28 28),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2122,(R Z7766 u118 118),Z2122,Z2122⟩,(R (R Z3228 u118 118) u125 125),Z4720⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5212 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1190 24),Z6834,(R u24 Z1190 24),(R u24 Z1190 24)⟩,Z2354,Z3632⟩,⟨⟨(R u79 Z340 79),(R (R Z5765 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1512 26),Z7130,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u49 Z2547 49),Z3823⟩,⟨⟨(R Z591 u28 28),Z6067,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u102 Z1961 102),(R Z7642 u28 28),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2965,Z4424⟩,⟨⟨(R u79 Z788 79),Z6567,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2146,(R Z7846 u118 118),Z2146,Z2146⟩,(R u128 Z3316 128),(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5300,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6882,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u102 Z2383 102),Z3668⟩,⟨⟨(R Z402 u88 88),(R (R Z5783 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1629 u28 28) u64 64),Z7171,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2665,Z3878⟩,⟨⟨Z689,Z6131,Z689,Z689⟩,⟨Z2016,(R Z7681 u28 28),Z2016,Z2016⟩,(R u63 Z3037 63),Z4504⟩,⟨⟨Z952,Z6639,Z952,Z952⟩,Z2204,Z3380,(R (R (R Z4927 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5598 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1364 u28 28),(R Z7029 u118 118),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2491,Z3718⟩,⟨⟨(R u65 Z450 65),(R Z5838 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1736 u36 36),Z7391,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u49 Z2706 49),(R Z4052 u76 76)⟩,⟨⟨Z719,Z6291,Z719,Z719⟩,⟨(R u102 Z2059 102),(R Z7730 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3127 63),Z4632⟩,⟨⟨Z1004,Z6707,Z1004,Z1004⟩,Z2252,Z3498,(R (R (R Z5019 u36 36) u76 76) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20852 ok20852)
