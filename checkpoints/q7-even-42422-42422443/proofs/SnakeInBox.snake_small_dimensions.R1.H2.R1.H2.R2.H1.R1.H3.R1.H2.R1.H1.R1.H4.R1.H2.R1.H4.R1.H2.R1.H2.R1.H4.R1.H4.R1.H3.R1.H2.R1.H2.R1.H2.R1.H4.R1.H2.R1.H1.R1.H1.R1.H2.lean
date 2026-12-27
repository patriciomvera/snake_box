import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25924 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119859854393379) (lf 90117) (lf 90117)) (node (lf 32438747504683) (lf 8855256906177794457646) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332287348821) (lf 7305649318299359805448) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 7969885260326791331908) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624254603) (lf 927848737836482614) (lf 13624254603) (lf 13624254603)) (node (lf 16376021156) (lf 9298276011418640646208) (lf 16376021156) (lf 16376021156)) (node (lf 106994141370981130044981282) (lf 1062926485121630220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 974943)) (node (node (lf 1243039678521843730) (lf 774698307187736592) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11953940565910645915652) (lf 122607492284436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465828) (lf 90163980468260) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391773)) (node (node (lf 86441664369572614215221262) (lf 981870486714220572) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339913230) (lf 15839518828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 15838576700) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 1135014318145765392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 927837187193028654) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 104576584825608357357961242) (lf 127552476479496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186392) (lf 9003002007648207601732) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 9731940485) (lf 1135014320964337722) (lf 9731940485) (lf 9731940485)) (node (lf 33539064487979) (lf 1117024657037197396) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 14764703764) (lf 7315726437) (lf 7315726437)) (lf 1958079)) (node (node (lf 14429905047) (lf 927820694518611984) (lf 14429905047) (lf 14429905047)) (node (lf 7047159879) (lf 134155384815636) (lf 7047159879) (lf 7047159879)) (node (lf 1941613) (lf 8560262117887677497380) (lf 1941613) (lf 1941613)) (lf 3375405)) (node (node (lf 4362346525) (lf 7600842279266732589100) (lf 4362346525) (lf 4362346525)) (node (lf 63228026216531) (lf 945863686705791044) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 134153707094086) (lf 16846332147) (lf 16846332147)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 1080971123422527516) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 9298239972726016966702) (lf 130303739125901) (lf 130303739125901)) (node (lf 68725718605909) (lf 8560181037701221892104) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 8560280157574954451026) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 1135020368882270286) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860061) (lf 882780300131205128) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 1062957271447273492) (lf 15906676933) (lf 15906676933)) (lf 17249018097)) (node (node (lf 14698127515) (lf 8043555121041219354652) (lf 14698127515) (lf 14698127515)) (node (lf 99740291233317385788735498) (lf 1062954526426628132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 127554758180906) (lf 16175177957) (lf 16175177957)) (lf 3440961)) (node (node (lf 1368227) (lf 9150422824656682041388) (lf 1368227) (lf 1368227)) (node (lf 51132995624981) (lf 990900776048754758) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936101522781798484) (lf 134155988795496) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3457393))) (node (node (node (lf 1122313) (lf 1135014320024813612) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 1116994970223018042) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794719) (lf 8117306059743079727116) (lf 794719) (lf 794719)) (lf 141304224719069)) (node (node (lf 1224996691971768328) (lf 1117012567442522202) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11806492703664705568800) (lf 882810539720867852) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 93469494558756) (lf 16577781927) (lf 16577781927)) (lf 3244301)) (node (node (lf 87971467575436) (lf 6863008536317934354460) (lf 87971467575436) (lf 87971467575436)) (node (lf 1810629) (lf 13154115652) (lf 1810629) (lf 1810629)) (node (lf 7449927759) (lf 13153894456) (lf 7449927759) (lf 7449927759)) (lf 3457353)) (node (node (lf 11745419399) (lf 963864884700430380) (lf 11745419399) (lf 11745419399)) (node (lf 103367511432038939215151174) (lf 1062968266563772504) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1098999263142838328) (lf 7986667575) (lf 7986667575)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878296495001272336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 837765194645454894) (lf 102816082665643) (lf 102816082665643)) (node (lf 8120901719) (lf 8560027915313891016712) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 9002902928456405270596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13624369291) (lf 107214598307894) (lf 13624369291) (lf 13624369291)) (node (lf 1999012) (lf 963883576398102606) (lf 1999012) (lf 1999012)) (node (lf 1876163) (lf 90163980304404) (lf 1876163) (lf 1876163)) (lf 2105591)) (node (node (lf 1237015) (lf 6862972500923845558288) (lf 1237015) (lf 1237015)) (node (lf 6912860231) (lf 107758515421204) (lf 6912860231) (lf 6912860231)) (node (lf 7315742763) (lf 7969876235535350530084) (lf 7315742763) (lf 7315742763)) (lf 3473695)) (node (node (lf 1564833) (lf 1134992876326518812) (lf 1564833) (lf 1564833)) (node (lf 16040714439) (lf 1044932977064927282) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107241) (lf 115461874925636) (lf 132507192107241) (lf 132507192107241)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 878296495806578716) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 95663954755630) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003542139035) (lf 7748434226463977652232) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 8117477228414757322822) (lf 8389615675) (lf 8389615675))) (node (node (lf 95118293049477) (lf 963877535526600768) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816351084699) (lf 1080981565830070358) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 107756703383572) (lf 7852630117) (lf 7852630117)) (lf 8658067569)) (node (node (lf 14496825494) (lf 1134986279256752144) (lf 14496825494) (lf 14496825494)) (node (lf 5973254153) (lf 14966620196) (lf 5973254153) (lf 5973254153)) (node (lf 13429788193594314408036) (lf 9003056033251550101540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506479)) (node (node (lf 6510092321) (lf 9297942734051098345516) (lf 6510092321) (lf 6510092321)) (node (lf 102158438002440724053245970) (lf 972885278027612228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 118761349382226) (lf 16577880243) (lf 16577880243)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 878301994438541356) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 9297996782744185028662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332555767837) (lf 9002956938666584981512) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 8560280160873489334360) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 6443139139) (lf 11745222795) (lf 11745222795)) (node (lf 68723570745373) (lf 1044909887320743944) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369543845) (lf 1098987168514752532) (lf 15369543845) (lf 15369543845)) (lf 3162371)) (node (node (lf 14698111115) (lf 9297933718055750565916) (lf 14698111115) (lf 14698111115)) (node (lf 15772377291) (lf 972868785353195558) (lf 15772377291) (lf 15772377291)) (node (lf 16175177901) (lf 8707854088174666743850) (lf 16175177901) (lf 16175177901)) (lf 3547567)) (node (node (lf 1315075282931302404) (lf 864785692898099244) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 51133264076869) (lf 945866978798223434) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549875) (lf 8560235103986494619698) (lf 16980549875) (lf 16980549875)) (lf 3178869))) (node (node (node (lf 1122439) (lf 927848737299611694) (lf 1122439) (lf 1122439)) (node (lf 11289920813158002606098) (lf 9298239979323086733370) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827035) (lf 9395699724) (lf 1827035) (lf 1827035)) (lf 1153060609606975724)) (node (node (lf 1543675923) (lf 138551552344160) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 990868890211549196) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 11006345252) (lf 66528037642343) (lf 66528037642343)) (lf 3375377)) (node (node (lf 120956816408716) (lf 7084387479601361141788) (lf 120956816408716) (lf 120956816408716)) (node (lf 1810573) (lf 13557555274) (lf 1810573) (lf 1810573)) (node (lf 16175194343) (lf 14496235576) (lf 16175194343) (lf 16175194343)) (lf 3260747)) (node (node (lf 127005875364007) (lf 8855419034664868462636) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441748167) (lf 1099008066416705644) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 972885277557686332) (lf 16712130743) (lf 16712130743)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 878307490117713936) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 864786791604420654) (lf 129205167038635) (lf 129205167038635)) (node (lf 8120967257) (lf 97865662087176) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456473) (lf 7969939303522319876164) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944059559941) (lf 878307492936286266) (lf 15944059559941) (lf 15944059559941)) (node (lf 855784546461073558) (lf 1117010363385823316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892547) (lf 945847186716147732) (lf 1892547) (lf 1892547)) (lf 2056439)) (node (node (lf 1237139) (lf 783705506442493968) (lf 1237139) (lf 1237139)) (node (lf 127008023109831) (lf 111057050353684) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 7969885242734605287460) (lf 16846266603) (lf 16846266603)) (lf 3260709)) (node (node (lf 1564827) (lf 1080949679992864796) (lf 1564827) (lf 1564827)) (node (lf 1695889) (lf 111057050353724) (lf 1695889) (lf 1695889)) (node (lf 16175177961) (lf 129755526299716) (lf 16175177961) (lf 16175177961)) (lf 3342685))) (node (node (node (lf 4630618117) (lf 878301993364799516) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 963865984212058158) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191345281055680184474) (lf 74770817679368) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266875) (lf 8560262136579375169606) (lf 8255266875) (lf 8255266875))) (node (node (lf 6346382602072256233604) (lf 1116999922857476160) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1126004372998078618) (lf 1117012562409160794) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564517) (lf 129749620326420) (lf 7852564517) (lf 7852564517)) (lf 8658034785)) (node (node (lf 1269787) (lf 1134986279256850448) (lf 1269787) (lf 1269787)) (node (lf 1477237858288320520) (lf 891802892548751396) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 13429788193594314358828) (lf 7748515307749944885286) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277113)) (node (node (lf 1319057) (lf 819749695819005996) (lf 1319057) (lf 1319057)) (node (lf 981902380672499858) (lf 1044942878508122180) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 120960775323736) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 107213927120940) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1135007169977679926) (lf 1433647) (lf 1433647)) (node (lf 12839366271999406669852) (lf 8707854069482969071624) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 9003074085033454960744) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892968591) (lf 138551552344148) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 860277698176778252) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 1098993765584617492) (lf 6912794663) (lf 6912794663)) (lf 3260675)) (node (node (lf 33537050976269) (lf 7600842270470639566876) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410416439435) (lf 12819185706) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484269) (lf 11945869362) (lf 16980484269) (lf 16980484269)) (lf 3260741)) (node (node (lf 10773348923200854310916) (lf 927836087681400876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933972254741) (lf 1062960569982378058) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 108856349261880) (lf 16980549861) (lf 16980549861)) (lf 3252619))) (node (node (node (lf 1006739467) (lf 107214061436974) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 981890277923520576) (lf 12550824083) (lf 12550824083)) (node (lf 12986944728738600517664) (lf 111060070252556) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1153060609204256988)) (node (node (lf 12013723795) (lf 6346382602065745772560) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 1099000914021089292) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 115459727441956) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522833)) (node (node (lf 270351) (lf 9150422815860589019164) (lf 270351) (lf 270351)) (node (lf 15906611341) (lf 14967046232) (lf 15906611341) (lf 15906611341)) (node (lf 16040943791) (lf 16375513144) (lf 16040943791) (lf 16040943791)) (lf 3457359)) (node (node (lf 15637733513) (lf 1135001672419639340) (lf 15637733513) (lf 15637733513)) (node (lf 119311441649815) (lf 7748263089678137262088) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 972886377069330492) (lf 16577781943) (lf 16577781943)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 981891930814890000) (lf 1597575) (lf 1597575)) (node (lf 129205167022219) (lf 8855301942174068244526) (lf 129205167022219) (lf 129205167022219)) (node (lf 51133398278219) (lf 108860778528776) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185305) (lf 8117540277710028996676) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731940491) (lf 981891933633462330) (lf 9731940491) (lf 9731940491)) (node (lf 66524816023607) (lf 1135026961187029076) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 13153894420) (lf 1990851) (lf 1990851)) (lf 2023663)) (node (node (lf 12282159251) (lf 819734302656217104) (lf 12282159251) (lf 12282159251)) (node (lf 1035945575395639430) (lf 120952655151124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 8117513238520078680100) (lf 16846250187) (lf 16846250187)) (lf 3162411)) (node (node (lf 1826967) (lf 9298275991627431346204) (lf 1826967) (lf 1826967)) (node (lf 50033618231379) (lf 120952655151164) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 118760544075846) (lf 1990771) (lf 1990771)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 107212853379100) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 1080959575597514798) (lf 59927477723149) (lf 59927477723149)) (node (lf 1810525) (lf 8560172030501967134728) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 8560280153176907939914) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 981897981551394894) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026781) (lf 74773166194696) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 945863679390810132) (lf 16443580645) (lf 16443580645)) (lf 8657838145)) (node (node (lf 85232590957988797898440714) (lf 7084324429206577840156) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12175328519692063694914) (lf 972867685841567780) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 107763548586026) (lf 16980484331) (lf 16980484331)) (lf 3522875)) (node (node (lf 319523) (lf 7084387488397454164012) (lf 319523) (lf 319523)) (node (lf 64327403610195) (lf 1098986074036666436) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 127558113624156) (lf 68727597867093) (lf 68727597867093)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 107213927219244) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 9150449853951027707962) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832853149) (lf 1062926485121302540) (lf 14832853149) (lf 14832853149)) (lf 114852675792889672121417788)) (node (node (lf 10035172900632860393480) (lf 1117010368419266646) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1564847) (lf 9396019212) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 1044956066809085972) (lf 15638257831) (lf 15638257831)) (lf 3326211)) (node (node (lf 85835946946058649289785356) (lf 783712103512260636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1941707) (lf 12819251250) (lf 1941707) (lf 1941707)) (node (lf 7584211047) (lf 120958225186866) (lf 7584211047) (lf 7584211047)) (lf 3211591)) (node (node (lf 1368103) (lf 94564443127852) (lf 1368103) (lf 1368103)) (node (lf 64327672045589) (lf 1062964968028889170) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 1098986069003108408) (lf 8121147479) (lf 8121147479)) (lf 3539321))) (node (node (node (lf 5033517067) (lf 1116999921649516590) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 1135012667535818816) (lf 133603213598867) (lf 133603213598867)) (node (lf 876645) (lf 127552744914956) (lf 876645) (lf 876645)) (lf 1007735)) (node (node (lf 14161436819) (lf 6420241635954756255760) (lf 14161436819) (lf 14161436819)) (node (lf 1728707) (lf 122606686879764) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 129753378816036) (lf 136905372803301) (lf 136905372803301)) (lf 3277077)) (node (node (lf 778267) (lf 8855301932278463594524) (lf 778267) (lf 778267)) (node (lf 43435743043599) (lf 15570821224) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 14093533244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293523)) (node (node (lf 127554490237064) (lf 6863008546213539004462) (lf 127554490237064) (lf 127554490237064)) (node (lf 9076798002144061571222) (lf 9126969352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 1098993765584617532) (lf 66528440295481) (lf 66528440295481)) (lf 107215269134371))))) (node (node (node (node (node (lf 155653) (lf 136352529055779) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 9297978763947629002798) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973401685) (lf 7748371176069194350600) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943320) (lf 8117459212916736180292) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11476787339) (lf 107214598209590) (lf 11476787339) (lf 11476787339)) (node (lf 1999026) (lf 113256140800078) (lf 1999026) (lf 1999026)) (node (lf 1892581) (lf 7748515293456293724172) (lf 1892581) (lf 1892581)) (lf 909407)) (node (node (lf 1243039678052057092) (lf 8855211853688846254096) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 125357547602052) (lf 14965735444) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 1062939679261130788) (lf 1925227) (lf 1925227)) (lf 3490077)) (node (node (lf 1319067) (lf 85768350105628) (lf 1319067) (lf 1319067)) (node (lf 13893198023) (lf 16376127604) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 16375513148) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473751))) (node (node (node (lf 1089541) (lf 774704900767768604) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 9298086850338686091310) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 129751499767816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180968664) (lf 8707908145663846449220) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 95118293082253) (lf 927848738507571264) (lf 95118293082253) (lf 95118293082253)) (node (lf 67624059232299) (lf 1135039055815114836) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852597349) (lf 15570108436) (lf 7852597349) (lf 7852597349)) (lf 9445859000902036996286)) (node (node (lf 14563860617) (lf 79171280338960) (lf 14563860617) (lf 14563860617)) (node (lf 5973270537) (lf 860280998322323492) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930667) (lf 8560280132286187012132) (lf 68727060930667) (lf 68727060930667)) (lf 3457325)) (node (node (lf 6509830173) (lf 783720898799976492) (lf 6509830173) (lf 6509830173)) (node (lf 63228026183699) (lf 945863680263340100) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662547) (lf 120959835799626) (lf 16443662547) (lf 16443662547)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 1116999920441557020) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 9298276001523035996206) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133398294557) (lf 9002902895471056437256) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 8707854110164899299410) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 117660831105108) (lf 9731956875) (lf 9731956875)) (node (lf 35738221912093) (lf 909801897895477256) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676901) (lf 1098986069003108372) (lf 15906676901) (lf 15906676901)) (lf 17249018049)) (node (node (lf 12550627475) (lf 774704904257503260) (lf 12550627475) (lf 12550627475)) (node (lf 14698537163) (lf 1062939679261450276) (lf 14698537163) (lf 14698537163)) (node (lf 132507057823917) (lf 129753781469226) (lf 132507057823917) (lf 132507057823917)) (lf 3473729)) (node (node (lf 1400995) (lf 9297996777246626889772) (lf 1400995) (lf 1400995)) (node (lf 64327135158341) (lf 1044943972181205062) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250566740) (lf 134156257230956) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3482023))) (node (node (node (lf 1140924423) (lf 878301994572759086) (lf 1140924423) (lf 1140924423)) (node (lf 1071961176664227982) (lf 1135009369000935482) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778331) (lf 8560027917512914272268) (lf 778331) (lf 778331)) (lf 141304224653533)) (node (node (lf 9731940489) (lf 1135026965952036954) (lf 9731940489) (lf 9731940489)) (node (lf 12953567392) (lf 882782499154460684) (lf 12953567392) (lf 12953567392)) (node (lf 15503777959) (lf 8117333094534983532580) (lf 15503777959) (lf 15503777959)) (lf 3260685)) (node (node (lf 990879889489084556) (lf 7084369465202851627036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1941701) (lf 14966882372) (lf 1941701) (lf 1941701)) (node (lf 7449927727) (lf 13288128568) (lf 7449927727) (lf 7449927727)) (lf 3162443)) (node (node (lf 15503581351) (lf 8855401020266358947884) (lf 15503581351) (lf 15503581351)) (node (lf 103366625961301253300994070) (lf 1044956066809110620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130803) (lf 891820483057057852) (lf 16712130803) (lf 16712130803)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 878297594512916496) (lf 1106053) (lf 1106053)) (node (lf 96218878664843) (lf 8855274920576303972398) (lf 96218878664843) (lf 96218878664843)) (node (lf 6510288981) (lf 8707601867903835865096) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955257345633878072) (lf 8117477227315245695044) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13624500363) (lf 1080971125167358006) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 981897974907617358) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 891802890870751252) (lf 1876131) (lf 1876131)) (lf 2105583)) (node (node (lf 3691175955) (lf 7084333429808762830864) (lf 3691175955) (lf 3691175955)) (node (lf 5302181895) (lf 122608700391444) (lf 5302181895) (lf 5302181895)) (node (lf 7449960523) (lf 8560172045895129923620) (lf 7449960523) (lf 7449960523)) (lf 3522847)) (node (node (lf 1826977) (lf 963856088607408156) (lf 1826977) (lf 1826977)) (node (lf 13893165199) (lf 127550328922168) (lf 13893165199) (lf 13893165199)) (node (lf 16175194349) (lf 118760409858116) (lf 16175194349) (lf 16175194349)) (lf 3178845))) (node (node (node (lf 4630585349) (lf 783712100156727324) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 1080959575597416494) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003407855819) (lf 7969795155348894924808) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332443) (lf 7969939304621831503942) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537246853) (lf 981891934036115520) (lf 10537246853) (lf 10537246853)) (node (lf 138001260109995) (lf 1117010363385905238) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 115454224302100) (lf 7315693637) (lf 7315693637)) (lf 8658067553)) (node (node (lf 14496743560) (lf 963849491537641488) (lf 14496743560) (lf 14496743560)) (node (lf 7046995977) (lf 882810541331480612) (lf 7046995977) (lf 7046995977)) (node (lf 13429734148749317144620) (lf 11140562982) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522863)) (node (node (lf 1319069) (lf 6863008545114027376684) (lf 1319069) (lf 1319069)) (node (lf 102158438020455122562727954) (lf 990899676335603775) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 120960372670546) (lf 16846315731) (lf 16846315731)) (lf 3342691))) (node (node (node (lf 4765048839) (lf 878304193461829676) (lf 4765048839) (lf 4765048839)) (node (lf 129753983303820) (lf 864791189650931766) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725987057693) (lf 8117540244724680163336) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 9003002018643323879512) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 13087014996) (lf 13892706443) (lf 13892706443)) (node (lf 532543) (lf 1062924286098661384) (lf 532543) (lf 532543)) (node (lf 9003074085041038983332) (lf 1098989367538040852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3187075)) (node (node (lf 14698373275) (lf 6715398554930970476572) (lf 14698373275) (lf 14698373275)) (node (lf 14698504331) (lf 990883183862710310) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 9003001993354556440618) (lf 16980484325) (lf 16980484325)) (lf 3178821)) (node (node (lf 1315106069726666786) (lf 8855301941074556616748) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 64327672078421) (lf 972888576562495562) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028069) (lf 8560262125584258891826) (lf 139104933028069) (lf 139104933028069)) (lf 3277173))) (node (node (node (lf 1122437) (lf 107214061338670) (lf 1122437) (lf 1122437)) (node (lf 12550856883) (lf 9298276008120105762874) (lf 12550856883) (lf 12550856883)) (node (lf 1827031) (lf 9395732492) (lf 1827031) (lf 1827031)) (lf 1153060609606975708)) (node (node (lf 3422724115) (lf 1117024662070427760) (lf 3422724115) (lf 3422724115)) (node (lf 565315) (lf 1044912086343999500) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 107763145932836) (lf 66528037642341) (lf 66528037642341)) (lf 3408145)) (node (node (lf 120957017759884) (lf 837755298235498524) (lf 120957017759884) (lf 120957017759884)) (node (lf 1941645) (lf 13556768842) (lf 1941645) (lf 1941645)) (node (lf 16175194319) (lf 14764703800) (lf 16175194319) (lf 16175194319)) (lf 3293515)) (node (node (lf 8486322024707295297670) (lf 9150566939844758159404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804250415315) (lf 630578715964833800) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 990899676335603772) (lf 16577880279) (lf 16577880279)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 927848735286345744) (lf 1138823) (lf 1138823)) (node (lf 129204227498123) (lf 7896071250339426730030) (lf 129204227498123) (lf 129204227498123)) (node (lf 16711885015) (lf 9127264264) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 8117513256112264724548) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 24740957921293) (lf 927848738104918074) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974220161190) (lf 119853210615892) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892515) (lf 11408850964) (lf 1892515) (lf 1892515)) (lf 2056431)) (node (node (lf 1237127) (lf 8855220860888101011472) (lf 1237127) (lf 1237127)) (node (lf 1035945575865442498) (lf 122609103093780) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 8117459195324550135844) (lf 15906726059) (lf 15906726059)) (lf 3309861)) (node (node (lf 1826971) (lf 1116978477548699676) (lf 1826971) (lf 1826971)) (node (lf 1974417) (lf 122609103093820) (lf 1974417) (lf 1974417)) (node (lf 17248952557) (lf 134153572876356) (lf 17248952557) (lf 17248952557)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 878304192388087836) (lf 2483200005) (lf 2483200005)) (node (lf 33538124849165) (lf 9298122879135705120814) (lf 33538124849165) (lf 33538124849165)) (node (lf 9224371956933029675162) (lf 990866690986704904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 9002983994349209714758) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 1135014321366990912) (lf 1171471) (lf 1171471)) (node (lf 1126004372998013082) (lf 1135026961187078234) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778560549) (lf 134148203708436) (lf 6778560549) (lf 6778560549)) (lf 8658034753)) (node (node (lf 3959660571) (lf 6420241642551826022428) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 909832139095752740) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 97867943788586) (lf 139104396091627) (lf 139104396091627)) (lf 3326265)) (node (node (lf 1581217) (lf 819749696624312364) (lf 1581217) (lf 1581217)) (node (lf 1089988771729391762) (lf 1044942872669577284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 127557845188696) (lf 2007157) (lf 2007157)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 963877534184423468) (lf 13355786375) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 864793388674187322) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12839492374438441861148) (lf 9003056017858387312648) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792889672658419804)) (node (node (lf 7600842263877932630150) (lf 981902379597906006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581247) (lf 860280996711710732) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 990910671452045332) (lf 16040927463) (lf 16040927463)) (lf 3285391)) (node (node (lf 51129237020685) (lf 783712102706954268) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 11409285162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167084) (lf 107764085456946) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293509)) (node (node (lf 1417381) (lf 8855364991469339918380) (lf 1417381) (lf 1417381)) (node (lf 64327403610133) (lf 1062972121162809418) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863588) (lf 120952453562424) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3424633))) (node (node (node (lf 1812045835) (lf 1080959575597105187) (lf 1812045835) (lf 1812045835)) (node (lf 16308986035) (lf 105559559405632) (lf 16308986035) (lf 16308986035)) (node (lf 106390194929471084095537184) (lf 115458116829196) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 1056887)) (node (node (lf 14161207443) (lf 6420169578360718196752) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 105014366601236) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 118758262374436) (lf 136905372803303) (lf 136905372803303)) (lf 3178773)) (node (node (lf 778273) (lf 9297996768450533867548) (lf 778273) (lf 778273)) (node (lf 1062970471896088716) (lf 14765514844) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911055) (lf 13153894460) (lf 16040911055) (lf 16040911055)) (lf 3490127)) (node (node (lf 15637717129) (lf 9150666019036560490540) (lf 15637717129) (lf 15637717129)) (node (lf 135804116164807) (lf 8117197971152999383048) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 990900775847247932) (lf 16577650871) (lf 16577650871)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 107212048171024) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 9150449847353957941294) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 67626072694859) (lf 115457848393736) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284712) (lf 8560262135479863541828) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 95118293049483) (lf 107214866743354) (lf 95118293049483) (lf 95118293049483)) (node (lf 171528109367350) (lf 131948912312404) (lf 171528109367350) (lf 171528109367350)) (node (lf 1990819) (lf 13288128532) (lf 1990819) (lf 1990819)) (lf 2023647)) (node (node (lf 14429642899) (lf 9297978747454954586128) (lf 14429642899) (lf 14429642899)) (node (lf 5973270597) (lf 127550328922132) (lf 5973270597) (lf 5973270597)) (node (lf 16846250155) (lf 8560235096289913225252) (lf 16846250155) (lf 16846250155)) (lf 3244331)) (node (node (lf 8191210140627507527822) (lf 6715398563727063498796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63227757764691) (lf 129749620613180) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 120959567364166) (lf 7852679251) (lf 7852679251)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 963877533110681628) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 1116988373153349678) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332555817045) (lf 9002893888271801679880) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 8117540285406610391122) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 113262784675918) (lf 5301739535) (lf 5301739535)) (node (lf 68723839311931) (lf 738665112055087112) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 972885277557686292) (lf 15638241477) (lf 15638241477)) (lf 17249050873)) (node (node (lf 10537361555) (lf 7600833263271384809500) (lf 10537361555) (lf 10537361555)) (node (lf 12175256455500754599946) (lf 990882084351082532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104127639725) (lf 108863060230186) (lf 139104127639725) (lf 139104127639725)) (lf 3350935)) (node (node (lf 352291) (lf 837764094328520748) (lf 352291) (lf 352291)) (node (lf 48933972369429) (lf 1099000917779185732) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306045013) (lf 129757136912476) (lf 66528306045013) (lf 66528306045013)) (lf 3375473))) (node (node (node (lf 13355901063) (lf 1080971124496269356) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 9298023806540972556346) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103053766813) (lf 90169349013516) (lf 139103053766813) (lf 139103053766813)) (lf 139105067245805)) (node (node (lf 1224988445433233416) (lf 1135024766928781398) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1581121) (lf 14966423564) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1062970465587003412) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 85837127537679366701088780) (lf 8855220867485170778140) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663117) (lf 1564728) (lf 1663117) (lf 1663117)) (node (lf 7584211023) (lf 129754318340146) (lf 7584211023) (lf 7584211023)) (lf 3227975)) (node (node (lf 56628540137479) (lf 1080958476085788716) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327135043605) (lf 1098993770618060882) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 1062960569982206008) (lf 8121147447) (lf 8121147447)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 1135014320159031342) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 1080969471202164800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942181) (lf 129751768203276) (lf 942181) (lf 942181)) (lf 1007727)) (node (node (lf 945853788618670227) (lf 6715389541134645952528) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1613893) (lf 1564692) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 134151425392676) (lf 16175145189) (lf 16175145189)) (lf 3293461)) (node (node (lf 188431) (lf 9150449837458353291292) (lf 188431) (lf 188431)) (node (lf 61028197556239) (lf 15571083368) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 14496235580) (lf 1974385) (lf 1974385)) (lf 3391829)) (node (node (lf 15570616456) (lf 7084369475098456277038) (lf 15570616456) (lf 15570616456)) (node (lf 9076798002144061472918) (lf 1062924286098046984) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 990910671452045372) (lf 66528306077785) (lf 66528306077785)) (lf 113262784528419))))) (node (node (node (node (node (lf 286725) (lf 138551552344099) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 7084387489496965791790) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510288983) (lf 7969732104954111623176) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950812216) (lf 8560181070686570725444) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624270987) (lf 963877534855512118) (lf 13624270987) (lf 13624270987)) (node (lf 16376021156) (lf 1080977167783460942) (lf 16376021156) (lf 16376021156)) (node (lf 1925349) (lf 8707854071681992327180) (lf 1925349) (lf 1925349)) (lf 115457138689183988937637950)) (node (node (lf 10182981046450943836164) (lf 9150359758868735950864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630279) (lf 6375833620) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 990882084149493796) (lf 8255283307) (lf 8255283307)) (lf 3522845)) (node (node (lf 1319063) (lf 1080949679992766492) (lf 1319063) (lf 1319063)) (node (lf 16040714443) (lf 16375513183) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 108864805060676) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359067))) (node (node (node (lf 872488965) (lf 774708756574732316) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 963865983540953134) (lf 1417261) (lf 1417261)) (node (lf 138003542139091) (lf 134149546344456) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 9003056050843736145988) (lf 2056315) (lf 2056315))) (node (node (lf 10537279629) (lf 105558753935395) (lf 10537279629) (lf 10537279629)) (node (lf 94905178124558541550665754) (lf 1135043453861691476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 15838576660) (lf 7047258181) (lf 7047258181)) (lf 2105473)) (node (node (lf 14563942537) (lf 1080943082922999824) (lf 14563942537) (lf 14563942537)) (node (lf 7047012361) (lf 12819136548) (lf 7047012361) (lf 7047012361)) (node (lf 62129722662957) (lf 8707854084876131860516) (lf 62129722662957) (lf 62129722662957)) (lf 3359023)) (node (node (lf 4362346513) (lf 783720899605282860) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 1004418178778546244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 127556905664586) (lf 16443662515) (lf 16443662515)) (lf 3228003))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1006706695) (lf 1006706695)) (node (lf 95119165653132) (lf 7084387493895012302902) (lf 95119165653132) (lf 95119165653132)) (node (lf 68725718605853) (lf 8117477194329896861704) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 9003002015344788996178) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745239183) (lf 119859854393428) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311917) (lf 972852292678778888) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 972886377069330452) (lf 16443547845) (lf 16443547845)) (lf 17248952513)) (node (node (lf 14698111123) (lf 8855211860285916020764) (lf 14698111123) (lf 14698111123)) (node (lf 15772278987) (lf 12819152934) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 8117450191423830261802) (lf 16980517101) (lf 16980517101)) (lf 3506497)) (node (node (lf 1466531) (lf 7600923344060025405484) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 1062958370959122502) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 8117459203021131530290) (lf 139104933028083) (lf 139104933028083)) (lf 3506545))) (node (node (node (lf 1140924421) (lf 878304193596047406) (lf 1140924421) (lf 1140924421)) (node (lf 8781505959233624260750) (lf 963872581281824826) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778327) (lf 93467883945996) (lf 778327) (lf 778327)) (lf 139104664527069)) (node (node (lf 720655664502898824) (lf 131954482479200) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 140750441922720) (lf 909804096918732812) (lf 140750441922720) (lf 140750441922720)) (node (lf 9076870068535266164902) (lf 97867541135396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293453)) (node (node (lf 120957017759898) (lf 819740899725983772) (lf 120957017759898) (lf 120957017759898)) (node (lf 1613965) (lf 13289119814) (lf 1613965) (lf 1613965)) (node (lf 7449731119) (lf 13556596792) (lf 7449731119) (lf 7449731119)) (lf 3195211)) (node (node (lf 12282290311) (lf 9150548925446248644652) (lf 12282290311) (lf 12282290311)) (node (lf 103367511432038939215151126) (lf 1062970465587028060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 909834881834975292) (lf 16712130791) (lf 16712130791)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 878301992559493136) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 9150422825756193669166) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526963769429) (lf 9002749773083725561864) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554793) (lf 8707773037675025088580) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7453250302387237781643) (lf 1116999922186387510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 117654187327572) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 1044925280483049492) (lf 1925351) (lf 1925351)) (lf 2105567)) (node (node (lf 5838659603) (lf 783705505637187600) (lf 5838659603) (lf 5838659603)) (node (lf 6912925767) (lf 108858027065364) (lf 6912925767) (lf 6912925767)) (node (lf 7181262891) (lf 8707745998485074772004) (lf 7181262891) (lf 7181262891)) (lf 3178789)) (node (node (lf 1269911) (lf 981870487116922908) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 107764957872188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 120959433146436) (lf 16175194345) (lf 16175194345)) (lf 3244381))) (node (node (node (lf 1409392645) (lf 783712101566103580) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 1116988373153251374) (lf 33538124898317) (lf 33538124898317)) (node (lf 138003407855771) (lf 8117369107938839773192) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 8117513257211776352326) (lf 8255332411) (lf 8255332411))) (node (node (lf 11610988677) (lf 107215269396544) (lf 11610988677) (lf 11610988677)) (node (lf 855786745484361882) (lf 1135024762163822678) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 134148203675668) (lf 7315693605) (lf 7315693605)) (lf 8658067521)) (node (node (lf 118757994446984) (lf 981863890047156240) (lf 118757994446984) (lf 118757994446984)) (node (lf 7047159817) (lf 882795693293994020) (lf 7047159817) (lf 7047159817)) (node (lf 13429788193594314407980) (lf 108862791794726) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162419)) (node (node (lf 10805813393) (lf 7084369473998944649260) (lf 10805813393) (lf 10805813393)) (node (lf 120410953375891) (lf 990899682979577924) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 129756465823826) (lf 16846315699) (lf 16846315699)) (lf 3424613))) (node (node (node (lf 9597689991) (lf 878307491996762156) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 100062001266742) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 68725718556701) (lf 8560262102494514708488) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 9003056061838852423768) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222791) (lf 131954482479188) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 76972189450252) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 972892974139195412) (lf 7047274567) (lf 7047274567)) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 6862972507520915324956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15772246155) (lf 1044926379995160614) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 8707908131370195288106) (lf 139104127590573) (lf 139104127590573)) (lf 3195205)) (node (node (lf 10773348923200854310916) (lf 9150449846254446313516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133264076821) (lf 990902975072010314) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980582645) (lf 9003001997752602951730) (lf 16980582645) (lf 16980582645)) (lf 3309941))) (node (node (node (lf 1187977) (lf 963877534318641198) (lf 1187977) (lf 1187977)) (node (lf 12282388627) (lf 927847081992372288) (lf 12282388627) (lf 12282388627)) (node (lf 1827023) (lf 107761535320076) (lf 1827023) (lf 1827023)) (lf 1153060609606910172)) (node (node (lf 5570207763) (lf 1135039060579942512) (lf 5570207763) (lf 5570207763)) (node (lf 581699) (lf 1062926485121916940) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 108862657576996) (lf 8121032805) (lf 8121032805)) (lf 3457297)) (node (node (lf 270363) (lf 837755299040804892) (lf 270363) (lf 270363)) (node (lf 14832672909) (lf 14094426194) (lf 14832672909) (lf 14832672909)) (node (lf 16175194287) (lf 15570108472) (lf 16175194287) (lf 16175194287)) (lf 3342667)) (node (node (lf 11208532105) (lf 1080958476085887020) (lf 11208532105) (lf 11208532105)) (node (lf 119311441748119) (lf 6051162634893771505672) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 1044942872669356092) (lf 16577880247) (lf 16577880247)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 107212048072720) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 8043645202929371578414) (lf 102816082649227) (lf 102816082649227)) (node (lf 16644776150) (lf 9127297032) (lf 16644776150) (lf 16644776150)) (node (lf 141303956283609) (lf 8707809066472044118084) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9887652990688889487364) (lf 107214866645050) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107989974220161174) (lf 1080983764853276756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990891) (lf 458772) (lf 1990891) (lf 1990891)) (lf 2056415)) (node (node (lf 1499287) (lf 9150368766067990708240) (lf 1499287) (lf 1499287)) (node (lf 963883583311200390) (lf 115455096930324) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 8560181053094384680996) (lf 16040943819) (lf 16040943819)) (lf 3326245)) (node (node (lf 1237135) (lf 1134992876326617116) (lf 1237135) (lf 1237135)) (node (lf 16107815056) (lf 115455096930364) (lf 16107815056) (lf 16107815056)) (node (lf 17248952553) (lf 111063962566726) (lf 17248952553) (lf 17248952553)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 878307490923020316) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723173) (lf 981880382721572910) (lf 59927477723173) (lf 59927477723173)) (node (lf 9224371956933029609626) (lf 7305793433487435923464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 9003002008747719229510) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973579) (lf 113262784577614) (lf 1140973579) (lf 1140973579)) (node (lf 9224227823600260169882) (lf 1117024657037197408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304034852) (lf 891820483057057812) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 8657969249)) (node (node (lf 6107144219) (lf 6715389547731715719196) (lf 6107144219) (lf 6107144219)) (node (lf 58829979639883) (lf 909817291058266148) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 11408965674) (lf 16175177963) (lf 16175177963)) (lf 3359035)) (node (node (lf 12953329809) (lf 8855256905078282829868) (lf 12953329809) (lf 12953329809)) (node (lf 1089990970752647314) (lf 1062957277017636932) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867123) (lf 129756868477016) (lf 68727597867123) (lf 68727597867123)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 981891932693938220) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 864793389479493690) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492374438441811996) (lf 9395404812) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792889672658419772)) (node (node (lf 1187857) (lf 117660831187030) (lf 1187857) (lf 1187857)) (node (lf 1564859) (lf 765688908842614796) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 1044953867785797652) (lf 16577798375) (lf 16577798375)) (lf 3293443)) (node (node (lf 51131384569877) (lf 7895990175650529263644) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663173) (lf 882810541734133802) (lf 1663173) (lf 1663173)) (node (lf 1957999) (lf 115460666966066) (lf 1957999) (lf 1957999)) (lf 3342661)) (node (node (lf 1351813) (lf 9150512896649229615148) (lf 1351813) (lf 1351813)) (node (lf 64327672045637) (lf 990907373118521426) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 129749620326456) (lf 2023543) (lf 2023543)) (lf 3449251))) (node (node (node (lf 2885787659) (lf 1080959575597277230) (lf 2885787659) (lf 2885787659)) (node (lf 16308920467) (lf 1080969471202066496) (lf 16308920467) (lf 16308920467)) (node (lf 12987084341976450695200) (lf 118756651761676) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056879)) (node (node (lf 12013756563) (lf 7084252365015470014480) (lf 12013756563) (lf 12013756563)) (node (lf 1630403) (lf 90166329114644) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 120957285662756) (lf 16175145191) (lf 16175145191)) (lf 3195157)) (node (node (lf 221207) (lf 864776895999770652) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 14764728412) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 13288128572) (lf 16040911023) (lf 16040911023)) (lf 3162451)) (node (node (lf 11141415048) (lf 9298239971626505338924) (lf 11141415048) (lf 11141415048)) (node (lf 9076798002144061571270) (lf 8707493781512778776584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150697582724241866934) (lf 1044943972181000252) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 1080971122617221136) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 9298023799943902789678) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 104576584825608357357961290) (lf 118756383326216) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284696) (lf 9002983993249698086980) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537246859) (lf 1080971125435793466) (lf 10537246859) (lf 10537246859)) (node (lf 171531867463734) (lf 136347495694420) (lf 171531867463734) (lf 171531867463734)) (node (lf 8929278100447367282850) (lf 14093533204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2023615)) (node (node (lf 12282159239) (lf 864770298930003984) (lf 12282159239) (lf 12282159239)) (node (lf 7047012421) (lf 129749620613140) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 9002956954059747770404) (lf 15772246187) (lf 15772246187)) (lf 3309867)) (node (node (lf 1318945) (lf 6862972516317008347180) (lf 1318945) (lf 1318945)) (node (lf 47834460741651) (lf 891820484734795844) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679219) (lf 127556637229126) (lf 7852679219) (lf 7852679219)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 981891931620196380) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 1135002771931267118) (lf 95119232770189) (lf 95119232770189)) (node (lf 68725987057755) (lf 7969885227341442498568) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 8560262143176444936274) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 1080977173353726030) (lf 5301723147) (lf 5301723147)) (node (lf 33539064438813) (lf 12818907144) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241445) (lf 990899676335603732) (lf 15638241445) (lf 15638241445)) (lf 17249050865)) (node (node (lf 10537361547) (lf 774704903452196892) (lf 10537361547) (lf 10537361547)) (node (lf 12175328513094792527882) (lf 1044940127917113380) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 111062083518506) (lf 15906726061) (lf 15906726061)) (lf 3375425)) (node (node (lf 417827) (lf 837764095133827116) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 909835982755938374) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681428) (lf 134155183489116) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 1116987276527599660) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 102261024522298) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353181) (lf 738667308729532428) (lf 16980353181) (lf 16980353181)) (lf 139105067245789)) (node (node (lf 1224996691971784716) (lf 119859854442586) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 96718788228421268288241696) (lf 76972189777932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1098999263142838292) (lf 16040911015) (lf 16040911015)) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 9150368772665060474908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713357) (lf 1564732) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 134152364916786) (lf 7584210991) (lf 7584210991)) (lf 3260743)) (node (node (lf 10847144912192639614982) (lf 1116987273641623596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102762974726248130400518164) (lf 990910671653404760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896951) (lf 1098993765584617528) (lf 7986896951) (lf 7986896951)) (lf 3219847))) (node (node (node (lf 10403029131) (lf 878304194132918326) (lf 10403029131) (lf 10403029131)) (node (lf 16443138213) (lf 1135012667535917120) (lf 16443138213) (lf 16443138213)) (node (lf 827459) (lf 134149814779916) (lf 827459) (lf 827459)) (lf 1007711)) (node (node (lf 1243008891726479364) (lf 7084324422609508073488) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 6778691653) (lf 778260) (lf 6778691653) (lf 6778691653)) (node (lf 16712016101) (lf 7305712384087305895972) (lf 16712016101) (lf 16712016101)) (lf 3326229)) (node (node (lf 778263) (lf 9298023790048298139676) (lf 778263) (lf 778263)) (node (lf 12322848423038629232654) (lf 15839256684) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856946281) (lf 14764703804) (lf 62129856946281) (lf 62129856946281)) (lf 3359063)) (node (node (lf 15570600072) (lf 819750795330633774) (lf 15570600072) (lf 15570600072)) (node (lf 9076798001593970114710) (lf 90169080578056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 1044953867785797692) (lf 66528306077753) (lf 66528306077753)) (lf 13086916643))))) (node (node (node (node (node (lf 155659) (lf 878287698908119056) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 837765193840148526) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526963769431) (lf 8117306057544056471560) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 8707755023276515573828) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476885643) (lf 981891933365026870) (lf 11476885643) (lf 11476885643)) (node (lf 16376021156) (lf 1117005965339295822) (lf 16376021156) (lf 16376021156)) (node (lf 1990885) (lf 11006148628) (lf 1990885) (lf 1990885)) (lf 2105595)) (node (node (lf 1243039678521843716) (lf 6715398548333900709904) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 5839118407) (lf 107764957872148) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 7305793448880598712356) (lf 7315742795) (lf 7315742795)) (lf 3359007)) (node (node (lf 1319055) (lf 1116978477548601372) (lf 1319055) (lf 1319055)) (node (lf 13893197967) (lf 16376389748) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200706664) (lf 111063828348996) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 774704902311346204) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 981880382318870574) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510733439131) (lf 7305712368694143107080) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 9003074065242245660740) (lf 8389615707) (lf 8389615707))) (node (node (lf 11611021453) (lf 107215269298240) (lf 11611021453) (lf 11611021453)) (node (lf 94905178124558541550600218) (lf 981902372954128470) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 16375513108) (lf 7047258149) (lf 7047258149)) (lf 8658067577)) (node (node (lf 10738647176) (lf 1116971880478834704) (lf 10738647176) (lf 10738647176)) (node (lf 7047159877) (lf 11006631972) (lf 7047159877) (lf 7047159877)) (node (lf 68727060930605) (lf 8707908128071660404772) (lf 68727060930605) (lf 68727060930605)) (lf 3408175)) (node (node (lf 6509830161) (lf 9150368781461153497132) (lf 6509830161) (lf 6509830161)) (node (lf 102157552558725185994768402) (lf 972885284470063172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 129755928952906) (lf 16577880275) (lf 16577880275)) (lf 3260771))) (node (node (node (lf 2617319431) (lf 878297596391964716) (lf 2617319431) (lf 2617319431)) (node (lf 129753983303844) (lf 837769591886659638) (lf 129753983303844) (lf 129753983303844)) (node (lf 68725987057749) (lf 8707809033486695284744) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298289549712696230074) (lf 9003056058540317540434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892722831) (lf 6443139107) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311901) (lf 990866691188293640) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 990900775847247892) (lf 16443547813) (lf 16443547813)) (lf 1157563659344281792)) (node (node (lf 12550627467) (lf 9150359765465805717532) (lf 12550627467) (lf 12550627467)) (node (lf 13893197963) (lf 882796792805621798) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 8707755008982864412714) (lf 139104396091565) (lf 139104396091565)) (lf 3522881)) (node (node (lf 1351717) (lf 864785692092792876) (lf 1351717) (lf 1351717)) (node (lf 64327135158293) (lf 1099000917913403462) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114419) (lf 8560181060790966075442) (lf 16712114419) (lf 16712114419)) (lf 3539313))) (node (node (node (lf 1188959098322862084) (lf 878307492130979886) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 1135009369001033786) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 8117333081340843999244) (lf 778319) (lf 778319)) (lf 9445872513900345131228)) (node (node (lf 1204243) (lf 136352529055840) (lf 1204243) (lf 1204243)) (node (lf 140750441922720) (lf 1004413776973873164) (lf 140750441922720) (lf 140750441922720)) (node (lf 1908841) (lf 11006312484) (lf 1908841) (lf 1908841)) (lf 3326221)) (node (node (lf 990879889489084556) (lf 9297978754052024352796) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1941725) (lf 13288333382) (lf 1941725) (lf 1941725)) (node (lf 16175194347) (lf 14093533240) (lf 16175194347) (lf 16175194347)) (lf 3244363)) (node (node (lf 15503646887) (lf 981879283209945132) (lf 15503646887) (lf 15503646887)) (node (lf 103367511432038939215052822) (lf 1062977062656868447) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 945863679390810172) (lf 16712130775) (lf 16712130775)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 878304191582781456) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 9297996778346138517550) (lf 102815948431499) (lf 102815948431499)) (node (lf 8120901717) (lf 93467615510536) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554777) (lf 9002920942854914785348) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1155085) (lf 1135014320695902262) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 1080981565829988436) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 882796790993436692) (lf 1990887) (lf 1990887)) (lf 2105535)) (node (node (lf 5838921751) (lf 8043564121643404345360) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821735768159698950) (lf 122608834625556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 9002893903664964468772) (lf 16040960235) (lf 16040960235)) (lf 3227941)) (node (node (lf 1269903) (lf 9298140883638609985564) (lf 1269903) (lf 1269903)) (node (lf 1974479) (lf 107758515421244) (lf 1974479) (lf 1974479)) (node (lf 141303419347177) (lf 127556503011396) (lf 141303419347177) (lf 141303419347177)) (lf 3277149))) (node (node (node (lf 2483134469) (lf 878297595318222876) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723179) (lf 1135002771931168814) (lf 59927477723179) (lf 59927477723179)) (node (lf 9224371956933029675210) (lf 8560090965708674318344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 8117540278809540624454) (lf 8255266907) (lf 8255266907))) (node (node (lf 11611119757) (lf 1080971125838446656) (lf 11611119757) (lf 11611119757)) (node (lf 1126004372998078634) (lf 1080983764853325914) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 120952453562388) (lf 7852564549) (lf 7852564549)) (lf 8658034801)) (node (node (lf 14496825480) (lf 1080943082923098128) (lf 14496825480) (lf 14496825480)) (node (lf 1477237858288320580) (lf 891817740586237988) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 13429788191944845590572) (lf 120957419880486) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277107)) (node (node (lf 12953329821) (lf 7600878308063751618604) (lf 12953329821) (lf 12953329821)) (node (lf 1089990970954113218) (lf 990899676537126980) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 134154512400466) (lf 16309182643) (lf 16309182643)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 927848737165393964) (lf 10134560903) (lf 10134560903)) (node (lf 129753983254668) (lf 1080963973643927606) (lf 129753983254668) (lf 129753983254668)) (node (lf 12839492374438441861204) (lf 9002983960264349253640) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 9003056064037875679324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706439) (lf 136352529055828) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 122604941901836) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 990907372917112852) (lf 7047274535) (lf 7047274535)) (lf 3227907)) (node (node (lf 1286173) (lf 7084333436405832597532) (lf 1286173) (lf 1286173)) (node (lf 129207314800843) (lf 1062940778773078054) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 11945836594) (lf 15906676909) (lf 15906676909)) (lf 3227973)) (node (node (lf 1315106069256880132) (lf 9298023798844391161900) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327403610181) (lf 1044946171204460618) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114405) (lf 107756703416376) (lf 16712114405) (lf 16712114405)) (lf 3342709))) (node (node (node (lf 1138699) (lf 981891932828155950) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 963875879145603136) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450695256) (lf 108861046964236) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 1139548161054703836)) (node (node (lf 5570256915) (lf 1135043458626453624) (lf 5570256915) (lf 5570256915)) (node (lf 614467) (lf 1062972117002059788) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 111061680865316) (lf 8121098345) (lf 8121098345)) (lf 3490065)) (node (node (lf 270359) (lf 8855274910680699322396) (lf 270359) (lf 270359)) (node (lf 15906414733) (lf 14496292952) (lf 15906414733) (lf 15906414733)) (node (lf 16040943823) (lf 15838576696) (lf 16040943823) (lf 16040943823)) (lf 3359055)) (node (node (lf 15637733541) (lf 1116987273641721900) (lf 15637733541) (lf 15637733541)) (node (lf 135804250415303) (lf 76974940848136) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 1098986069003108412) (lf 16577781975) (lf 16577781975)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 963877532305375248) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 864786792409727022) (lf 129205167055019) (lf 129205167055019)) (node (lf 1794139) (lf 107761266884616) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 9002956971651933814852) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9887652997285959254020) (lf 963877535123947578) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107989974220062870) (lf 1117012562409111636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925315) (lf 491540) (lf 1925315) (lf 1925315)) (lf 2056383)) (node (node (lf 1761431) (lf 9297942718657935556624) (lf 1761431) (lf 1761431)) (node (lf 1035941177349128326) (lf 122609640030228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 9002902910864219226148) (lf 16040943787) (lf 16040943787)) (lf 3227943)) (node (node (lf 1564823) (lf 9298239962830412316700) (lf 1564823) (lf 1564823)) (node (lf 1728595) (lf 118753631862844) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 115462009143366) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 927848736091652124) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 9298140893534214635566) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956382669815962) (lf 7969876220142187741192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 9003056051943247773766) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973575) (lf 963883583041880142) (lf 1140973575) (lf 1140973575)) (node (lf 35738222026797) (lf 1135043453861691488) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 909834881834975252) (lf 15906709733) (lf 15906709733)) (lf 8657969217)) (node (node (lf 6107389979) (lf 6862963500321660567580) (lf 6107389979) (lf 6107389979)) (node (lf 50033081278475) (lf 945860936114782244) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507057873069) (lf 11408998442) (lf 132507057873069) (lf 132507057873069)) (lf 3391803)) (node (node (lf 303139) (lf 9297978762848117375020) (lf 303139) (lf 303139)) (node (lf 8929206034056095482002) (lf 1062957271447494724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867109) (lf 134154915053656) (lf 68727597867109) (lf 68727597867109)) (lf 3342701))) (node (node (node (lf 13355835527) (lf 94568939520044) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 8855301948771138011194) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353243) (lf 882782497342128140) (lf 16980353243) (lf 16980353243)) (lf 114852675792889672658288700)) (node (node (lf 10035172900632860393480) (lf 1080981571400237142) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1564855) (lf 12818939916) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 1098997064119549972) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 51131384569869) (lf 8043564128240474112028) (lf 51131384569869) (lf 51131384569869)) (node (lf 1810635) (lf 1062942977796333610) (lf 1810635) (lf 1810635)) (node (lf 7584211051) (lf 118759201898546) (lf 7584211051) (lf 7584211051)) (lf 3162439)) (node (node (lf 1876133) (lf 963864884029325356) (lf 1876133) (lf 1876133)) (node (lf 51132995510293) (lf 1044950569250971730) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 945863679390810168) (lf 8121147495) (lf 8121147495)) (lf 3506553))) (node (node (node (lf 5033271307) (lf 1080971124630487086) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1116998268757901376) (lf 102816619585683) (lf 102816619585683)) (node (lf 12987084341976450662432) (lf 120955675049996) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 1056863)) (node (node (lf 14161240211) (lf 9297861653864642740240) (lf 14161240211) (lf 14161240211)) (node (lf 1663171) (lf 91265840758804) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 127554355527716) (lf 16712016103) (lf 16712016103)) (lf 3227925)) (node (node (lf 221199) (lf 864776896805077020) (lf 221199) (lf 221199)) (node (lf 61028197556295) (lf 14967079004) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 13556596796) (lf 16040714415) (lf 16040714415)) (lf 3277139)) (node (node (lf 15570616484) (lf 9298276000423524368428) (lf 15570616484) (lf 15570616484)) (node (lf 8191327264458147414166) (lf 738665108095533064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 990907372917112892) (lf 2039929) (lf 2039929)) (lf 107214597963811)))) (node (node (node (node (lf 1597587) (lf 1116999919636250640) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 927837186387722286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 104575551798932480008470554) (lf 120955406614536) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1121531563521933528) (lf 8707854102468317904964) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11610988683) (lf 1116999922454822970) (lf 11610988683) (lf 11610988683)) (node (lf 1531963) (lf 138546787385428) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 14496235540) (lf 1876069) (lf 1876069)) (lf 1958111)) (node (node (lf 14429642887) (lf 9298023783451228373008) (lf 14429642887) (lf 14429642887)) (node (lf 4765294601) (lf 129757338238996) (lf 4765294601) (lf 4765294601)) (node (lf 9224444023324234301610) (lf 8117540260117842952228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326251)) (node (node (lf 2214830097) (lf 7084333445201925619756) (lf 2214830097) (lf 2214830097)) (node (lf 63228026200147) (lf 909834883244310596) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577896691) (lf 129755660517446) (lf 16577896691) (lf 16577896691)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 107212853477404) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 9150666020136072118318) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332555816989) (lf 8117459179931387346952) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 9002984000946279481426) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723143) (lf 1117005970372755534) (lf 5301723143) (lf 5301723143)) (node (lf 68723570860077) (lf 9127583752) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 1044942872669356052) (lf 16443613413) (lf 16443613413)) (lf 17249050817)) (node (node (lf 12550643867) (lf 7895981168451274506268) (lf 12550643867) (lf 12550643867)) (node (lf 12175328519691862294538) (lf 1044925280483532836) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 120957688315946) (lf 139104396091621) (lf 139104396091621)) (lf 3408193)) (node (node (lf 1351843) (lf 8855274919476792344620) (lf 1351843) (lf 1351843)) (node (lf 64327672045651) (lf 1004418178912763974) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724918087124272316500) (lf 129757942218856) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 1116999921515298860) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 1080966172667183162) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138553297944732) (lf 7305649320498383061004) (lf 138553297944732) (lf 138553297944732)) (lf 141304224719085)) (node (node (lf 1224996691971784712) (lf 1080983770423492698) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11806492703664705601568) (lf 122604942229516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1099005860212703252) (lf 16577781959) (lf 16577781959)) (lf 3178765)) (node (node (lf 85837127663781805736280076) (lf 9297942725255005323292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906463885) (lf 13154902084) (lf 15906463885) (lf 15906463885)) (node (lf 7449960527) (lf 491576) (lf 7449960527) (lf 7449960527)) (lf 3424585)) (node (node (lf 12282355879) (lf 1135001672419541036) (lf 12282355879) (lf 12282355879)) (node (lf 1761367) (lf 1044953867785855064) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1062970465587003448) (lf 7986798647) (lf 7986798647)) (lf 3375485))) (node (node (node (lf 11476770955) (lf 878307492667850806) (lf 11476770955) (lf 11476770955)) (node (lf 1458340) (lf 9298239982621621616704) (lf 1458340) (lf 1458340)) (node (lf 942187) (lf 1062926485121597452) (lf 942187) (lf 942187)) (lf 974959)) (node (node (lf 10182981046450943836164) (lf 774698306382430224) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5704818693) (lf 1826836) (lf 5704818693) (lf 5704818693)) (node (lf 16712081641) (lf 8560090981101837107236) (lf 16712081641) (lf 16712081641)) (lf 3244315)) (node (node (lf 778255) (lf 927827291588378652) (lf 778255) (lf 778255)) (node (lf 12322920488879339945998) (lf 15838576735) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 15570108476) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408215)) (node (node (lf 1400875) (lf 819750796135940142) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 7231862342004387381256) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 1062970465587003452) (lf 66528305946681) (lf 66528305946681)) (lf 117660831105059))))))
set_option maxRecDepth 524288 in
private def p25924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0c1a942a5859a0a92153c2cd054d1086231842087c311941f043e588ca0f921f1c46507c50f9e23283e686fb119c1be438188ce0e0219dc2ef06750cfe177833e86730bbc19c43ab85e20eaa239c46108e511be230846e88e311842384f1583523c52785c2d51e150c0e17983029d8f11ac7634ed985aa3b620b3c0a502cd3ca60d38eba9d4b1ae475242078a1a081a1dbc5af076d3a361758e8c83a312b40e84ea1859a3a82298c2d90a61097e16c825e84cb0b64132438d88da0e3210dc1c30435087e0e1821e843b070c10e442f88d210ba1a9c2f706a50a4e16b8292852f0b5c14b43af85f20eba15ac2d505690abe16a82ae855b0b5415641eb838207aa110c1c304410ec617c83b086330bd418c43fd88d60ff21fdc46b07f50fe623583f885230b5c148429585ae0a5213dc1c504f5088e0e18222862f0bd418b431385ea0c4a18ac2f506290ed617c83b487eb11ac1fa43f788d60fda171c2d305c510de2348436886711a4219443188d210c221ac46908693b8e17c8ee29e4f06bc75f4e8788d63a1a747c2d71d1d3c962b685969e4704fc0b04f218ea61f3278fc1af05cd3c7637d87cc9e3714cc29f849c9e33033406480209e2f0b5c2f4811505293c5623086b908e538466508d7d02a231da648cc9107720f4c1e78cb89a630ae47894c9199220f1c1e18cba992333341ed8e1087670be41d94c8f991e32441ed8d30991f0f1c1e18c8e9e271124778477f82660572376c3c71c2505be35884651e1e0e643c287870fde1f8c3ca877f0dda05bc1f24f1183461e840ae87058e921c12778c1a91de13c3e09b863307321082786c1b1024d3c2e31d82ae82b73abc0ad447788c211da181c03d06053c2623584149e0f15a42b3849c9e0b0b5c08a82909e07068c2248f0188c21ac43768eff8c063bf63cc87d38faa1f4a77dc461034611242394ef999ba38841e28e449def1a243488666876716bc1d94eef9dde210a77acedf12f625c415b89469bf304f404d81609bdf1af42a38668996732cc6fc83c51bdd3bce6c98ca7078a36ba1d9c0f907653bc623086b908e63a9c72f441f826a0e6420f4eef91620ae444f4edf9dbe273415c89c085630b541584eed83060634093471f8a1201d424082050f561cec38f4eeb831606640934ee99dc206ac0c681649dcf09ec01082151dcb051c1594ee388d211ac1d744e189c213743514269837a09a2770c1ab024d3b7e15e82c314b13b7611c8c5a9db70f146fb4ed98c760ac268cc3d7078a34620b5c6bd02d53b5e17c83b29dab045414b4e7385ea135c18b42e585a606cc17247259ce61c92769c0b904ad059e0d6845d02cd0ace16a82b29da30b5431d82b282cf04fc0b3426385b2098a767c2d3035e0b8a766cc6518d608bc63d4e3184be15d62ba85710939386e7188e1b064a3802718c32b063e38c2765c6910d0e1882764c6a90cad3b1e08b83f89ce30bbc2868e71040d3b1601887dc840f06ec03c82068fbb12ac18047538f261d4a096c183031a04b237dc7930df51c6e17581531d1a1f743aa86fd8e761bf238bc48d091e191a376c40d08e507760d386b508c2157416880b9053e1e543cd87ef0f861c1c39287ed0dda1f04761825701ba037c2c1858503fe133c0238075004a142425082070e3a1c6c3c987d10daa1e9438b80090902077408585dd03021a14098862505653b0e2ae82d101720952760c7e10fc61ef275fc6bf05cd0b7e35582cb03520b1416f4ebd8d5a0b7275dc4610d6a11d23d7c4a90f5d3ae675886bb0d451cb603c8204825f1f6c396412b8256061409743b781f20eda752c2cb1d493ade39e8eb58fde1c92759c7970e031f8c3804eb18c6e18d424e4eaf82ee0372756c13508453aae2ae85849d5311840d48ea508ea3a9e3a2879d8f3e1e72752c1a905c13a8e08a81b302593a86319813705493a7e16a864302d7159c351416982d2060c0b54e9989023a6429747dd87b603ac08246dd8fba1b72311c63b0d45187e31186890c3d3a7635e86669d371ecc3874e998f621f6c3d141d1836e00bc0e84e978a0e14aa74ac1ab02513a4e3a787b38fa21eca748c64d0b811b4e36987cb0b81074611b81d09d1f17cc09082948ec71d8c3ed874a9d1b12bc01a83db06013a2e1e380ed02093a2625881d09d0f17cc09083f89d0b068c0c084730e0e1fbc3ca46eb81be1f843f186ea9d070414740c7110df31ee437c4e7f8ec61f6c36f4e7d8c1a184c3514e7b830e06141318699052d14c62b682628a5b01fc05844798a6211e42964e798a0e14ba73bc72d0fb61f22130c2d904c119c62368577071919be33786870ce139ae08a81268e3339ac38c4e758d0a16143f68e738fde1eea3abc7db0ec51b2e3658756800b1f6c38c4001800a000428482048f5f19342974733822e066a36dc6db0e651dde36987768d9b1b343d7472f8da61cba3acc6cd0eb139c619e86d70e3939be2978e6d8ec639ae3ed87b08ed71aa42c2425d85b2097236bc6d70ed539a617983029ccf1e6c08fc7c30dd9046e08d811f0041399608e81190041398e089811100410b9e16982e69cc302e406f4e5f85960b7a72ecc65046e350a72dcc5b19f208c46704c7d846e31f272cc187031e059a61ec31d06560c9c61e41cd836e073202cc05500b2066a72bc239045e319272ac22f046a3382729c1a905b9) (q (ReplayFast.packedGroup 6 0x404e6ce831f1b1d4046732802104da0a527a4ce63024d39262228443153d37f67a484729be338bc70c831d1c9137a66f88de9063a37f20dac1b505c5403e09083fca01b189c7804c7d99f631f46e1500b8bb21812079c0f701e6066a804c1b505cd401e611831f1b3d4016222833ea0070b5409f819a869305041a484349eb7032c7ad500199d231ac1148d369fff0a9c3918e5e9ffb0a9c391c7370e7d1c86289821e8477157415b820104761c843918eb50e8609540b88f549e9f06a47a74ffb83a6093a7fccf971fef399c06e4181830203727fac03901613f962bb8fe49fe7189c32c4ff18ee21e6a7f7c7351d413fb608b83fa9dcf11cc77386569fd707fc3a64f018d563c027f4cf1904c53f9e17c82f708613f9606882629fbf08047618fdf054d0d2e1a5814908693f8e095806b1cc604a27f0c06101bd3f6617386890d163f627b5cf6b02bd3f7e39b87268417082c1304fdd859a1cd436c82a50212099c14a4fdb826a10827ebc1df04be097434c8fd69fb3077c1318fd7832a0a5a7eac4e300ba0c62798c2090e9b0344798471d8dce1d5236ac6d50e391b36366874c9fa7190c10882b29f5f0b547d74fd19dce11ca7afc6391ebd3f3e08a81289f9b06a47a34fcb82960ac213bc20f04ed3f263c087988f0f1e1c3cb4fc7873210727e2ce5f02be1c0c3a24fc381760372397c11707f909de13b80208da31cbc3684f9182663e42392c7250b053f0609d813d00413e461608f909d7f06d475f4fbf88420ee43294181823e06027dec13f1da13ea62ae80b90f2a1e6c75a811f0f723b0c7d480dc9f771a24348866c9f731b9c3db4fb78c7619b27dac6ad05760ad27d9c5eb0d453ec62b2837e9f5f18fc15885a98b521a8a7d6c1af0d8a0b9a7d5c56504a93ea611885829e573cac1b94fa78e8a1e7423b4f6d827e3db236bc6d70e0d3e9601880969f471a441fc4fa183fe14841254f9f82660ae40af4f9d858e1ab472f4f9b833e3e5c2b1c2c10ac53e6605c80dc9f2f112c35584749f2b1afc1724f6d84123db47c9c69305653e4631482a69f1f144c10e4f8d898a39a2399c46b0e651d863b0879a9f1705047af4f3b9e76160a7c4c25d04c615c41104f879cce11da7c2ceb50dd13e0e0ca81269f0303041c04f7f88963d2a7bec645086d3d2e0d180931e523d2c3cd8177023e03722a1c54309393dee20283071ef3178408783e68ac718a409982cd08961aac0d184610f2a1e5c39a87010f5a0a9c152815d02be196432b87f500ea14242ce80eb0a561ec4002812f0e16081413485df0ac61e927bbc06d036203927bac11505293d0e2ad8f429ee702ec1c083250b093dc605c82b59cbe3d4c06e42798c7e050c13c82b49edf03147b6c20904c13dae38287ea9ed304dc2114f6783fe0922780cf0108e93d967a98e5e9ec7050421a4f618c4e108a7afc34308693d7674d852e9e97068c7a54f4d9e9a0dfa7adc34701193d661a185878296191421a45818b0e19d42c04f5783423d5635b8e5e9ea71bbc3a24f51818a09827a7c6b91cbd3d3619983729e973ca47a4ceb302bd3d1e35c8e5f1e8b3a9c23a4f4381760dfa7a0c63908693cfe2ad830707013cf63a387c69e773ccc23b4f398166037a79bc1350c4e0e642104f3588ea3cce3ce87c48de31bc406f4f318aee0982797c56504ad3cb66488ef29e1f1ddc3a84f038c4e1082760cec10cb13c0632c8ee78f5a1e5a76ecf291dab399c06f4ed38ea61c1a75ec7a50f293ab636c8794809f0134027819a9d531b5438346f18de21f1a744c6270f3d3a1605d80de9cf733ac2578cfa9ce30f0c64c4e538e721e82718cc230956305a3fac657095219620eec2d503b91fce0e28ee68e3f06ec38f47f188c23a120b7c5d902dd1fbe2068f008fdb0b5c76a47e385b238c23f0c40d1e05107e231841e8fbb0b2c75447db88c63c3a0b5c63702d51f5603c8e708fa308d476e47cb85a23b4a3e1c2cb1d791f0617587dc8e3700d438d472d8a1a1cb23cfc4631d591e4e0c48e7a8f1300cc74441c9836e0722170c2cb05c109561688254840b06ec102434185de0d023a4c1a51cc111d6230847484af0b4412b425385a2094a19ec2ef0679073e0db81ce839706dc0e543a98596394a16ec2cb05b90c061758300861f0bc41d442ed85da0c3a1d2c2f107490e9e17883a68847118c211437f88ce0dfa20ec46308391bfe3a486fe8e8f1d243a347398e921ce2395c7490e551bc63a486f08e071e7c38147738f3e1dca39dc79f0f111bbe3cf86ee80131cec00447158e761c52373c73b0dcd1b563c986d48dcb1e4c37247798f261de23dcc7c30f811dc63e187708ec31f0c3b047238f861c8a25ac7d509691e063ea87808ebf1f543af47ad8fc61f823c3c7e30f0d1dee3f1877a8e6f1f8c39b47a58fde1e9236cc7ef0db11e163f787848efb1fbc3be476f8fde1dba39ac7ef0e691eae3dc87ca8f1f1ee43c747318f721cc209cc7d102711e363e8878c8ecf1f443b346e18fa21b82385c7db0e151b263ed86c88eeb1f6c3ba46858fea1a123d4c7f30d091e9e3f886848f4b1fb434244b58f5a12d2240c7a709011e8e3d284808e171e8c24047098f561202383c7a90901060638481808dff1c2c0c046d98e0e060209cc6ff0271002636c80088dab1b5400446d18da20022367c6cf00111b2636480089e57) (ReplayFast.packedGroup 6 0x107a08ec11d2199407e1618f569f3b0b0480f434988b20d227cbc1a11f393e2e0d18f969ebf115c7af4ec588b23e2a396c2eb1d8906ee0dd872c8f1306dc3c443a98d720ea27c4cf890435437626984d50d45436e23a8ff10701436624884890a01435e02d8314a1ab06340c28162a1a7143c25b849ca1a3136c18b50cf80ae066a866c1e5052d432e05d837ca193070417a84e31d61431e21f8472a017101c8054f738ab602ec3a287430dde1dcc3dc8f7301bd43162b7849c9fef02e47fb8f288fbb1ae43ee50c38a4e1aa42c150c18176156c1c050bf8b4a174a85ec07f044142ee36182e4a16704d485950b988021f6c3c38470a16f068c0ae50b5834e406a859c1a302bd3e7e0d08f9e817b02ec05e86df0129402e358900a84d316741344e8380663a0c0e7508381da40fa83bd08313052d1620c9077168942c638986fb01f942be1e385bea06f40dc0e74b01962e0edc58050ad845a055c04b50ab8a260882854c1a90d720b847538f1487471b241d1870a952f2a5c54e843f130d4276235846921393e1e05d81a71f0e037a853c5130aa542967998582a14713141818eea8f4f180c3e987a6a1433bf4304509f8ec61f0284ec3b11dc6003c2438e688da71b4c3a846e3812e1b8c37c8106a13711a44c48a99087e2a7a23ec03508f902fe00980b0817b02f405f86c8a1333c742e05097852a0a5c137909583ce1272849c0c11f5542462a28394a11f422c23a508d8d6a3ca4845cf330b0942260538f76a10f168c77143b785f20eda842c0530629420e4c48981887a2602840c64502960aca295c507095614aa83fc1c1037e07da83ec6c10c41188e35e8622a0f703cc76b5079846e1e2283bc47f075541d674181d0a0e71c540e8505382a23a2a807c639085d401603b80949f8b050421b4fb580ee141c19e4f5d8d221a2476fc5d10cd139be2f9900e97b701dc2838e6f06792ee63898753176b00dc259830097631ae423a4bad8d660b743ec8604974f3d740e74ba183423f125c6c4b3006e07325b2c4b3006e40125aac24304fd2d06146829c967b142429747d98e8e1f6259bc6b30c0a1f643a382e096671acc17049c3858e270a597c1050df21d441804103895e00d408187550601040e07581029657414c3e64b23890a2c1e24a85d295c306947da424395c2090c5924af38eaa040e37e810286bf41cc3da852e84872bcc121835f209a2d7c57d8b6d16ba3a4483987cc95e709f45c1424384fa2e0c5af824316f92b4611e84c884870d7c56b904d048511f608186f90ea23a32121cb5b16ba090c2d982d50d1e1a741698afb16da00d41ed859b01da41240f9861b16f217f476f85bf1e3a04121afc35f095e2d7a1afcae1209a0b5416b8b071706169413d827d01ce2cdc57983c5006a1294255847b08fa1a5c0dc82d505ae169413d801504fa2cf45688b4116ca2c8c08186f30eea0c3c1ef835f166601e4364804b20762cba583cb2b04fa2ee2570d04d038e41d424f8bb1096612c42568ae117422ee45da85a516ca2e345838b5500662f6c11390250e261bec08183c107762eb45d3866520ed14ae1808e930a5541de30b85d2a0eb2bec5af904d20da0f145b6506d806e41b25edc0e717b541ce3a98e8ca00b40140e65069896e41a2748c3c70b363a42836d005039d41862fe85bea0bb0f141805005a0a61c4a5b2c2d505b2144c8334b4580ee106419f4ad383962af674d852a8d2f2d941b2906d0d2e41d455e84a7039a1c34389870f0eae1b943d98ad30d2e2d9483a8abd20da129c56b835506c22da45b98e790a0e4012569cb7d06c62d9234bcb6505f62af45a2905d0d2e2b4a82ecb45044a417455e822916a12d965af906d168a418418e8b6495a72d14112905d157a2b4c11590728d2f0dbc1ae869720e541d655e802f006e2b5c1b28b5ea0db41b45bc4abda0da2c945bc8b4503da41845b28325157941ce5a2822520ba2d7c5be8b5106de08a456b50718b463b5a837c4b91cd141b65a281f1209141ae30b850097b703b416a82d7209a09ec2d28bdaa0d31644280505d85aa0b5c16c821d20ba086a5d8cbb1094e12945954bb1976212cc59e506780fe088a34bc69705aa1a8416b82d9044a419c246851f03d6004c10d506785aa0b64112822b043a2d42832c48d03d5418e28e808b0445418616b82d920bf138c02e81eaa0bb123400981eaa00b01dc8028096a0b701dc828505987d2415e0298318a0ab01dc04b50538ea60c02828c7130dca025a827c5a30ba5413616a82d7209703e42d7827a9ecf023c7b35049832e062409344c985aa0b64820404380861324734504782063c742df50459f72025a821c4bb1cd1410603f821aa07f00cc0818e81039d40f61f4903b89ae0c6281cc1cd0b7e40de3d58710a06b1314181503389760c0a818ce67202d40be2ae8582a05b0b3431487a4a0571adc15ac1a5056940a60e181c104bd409e36282e48b5b1b0427f85968b5316b42d446598c52196213ac27501f6168c142420b80423c64105502580660722811c26104c608340f1849ca043176420486029f631bcc081478381823ec23bec6890d32165a3b8c0bb0f061df43b88795070219d480b42e383660b8a773c6ab1dcd3d4e7a982e0a03f04cc80ec6290549406e355843d08e9406635c90169f87069c7e15017834e11da80ac44b02bd))) (q (q (ReplayFast.packedGroup 6 0x37726eccdd9078e375a8e0cdb707b6327a8dfcd931b160f4c64c51bd9de60f1c1ed8d88a377166c2e04c19a026308460c831d182d404e809832506563612874c72f08293b7e349868b0cd23b7c2e48f06a11f1ad48474d99983a362c18f8d9884b7096c8ba4d3d8a0e34f2696c06d21d2017e02f8f0c808f01240238d2ca1d343a41b491b4a30b16bc8c251b7895a073a52aca5512ed467627f919ca35335846b1831f1825401e8038d909b3b46a48db8d9d0636363a8dbc321064e36126a1cd43236d46e60eb85d10995395661083291b1d350e72a8d43044e33e269bcd370462360272bc22d1cae350a8dbcd371b0208ac67451b58d261a2c33651b38d6a422a52aca55057a27228d8d153024d1f6635987d905c1465e8cb8945056e25ba8d7c201212546b689184ef211544762778584a1d343a4062911ca357333c1e18cbca2db04d421f90b6a1d31514287806d22da43a28d4cdb31b320c746c551a78d6e0b828d2c6b70b0539c67388c9ca3473e9c75251a19ad236cc2fe8db69e771ad479d519f835244f635c84771d4e3d3a4b6d13d12da0adc4a1519d8d161a648cdc5cd0c35466679e8f54a32f0b0c15c89bea27b0b0c15c89bca12f453484b5095a29a048488c913d2129456678591591db146562ec83e094cf299c15d82c712d9299e53382b91329464e3138135088a1082729c209048d29ae7c58e531f2125c653582bb058e25c2535c999057229aa8c8c18d032a0234731518f8b7210342238ee6a31b0ff445447d98fb2181a8bfc6b322fd462e0d48476a313153424e518783fa07dc03481ea9ed73dac23a516f8d2645bc2a38edf1e0d461607c83b4a307386c1fe516784d6459c15842dd8bb60a6416e42ed80960bb28c0c1a718791a862c486a0a2ff1a9c53e517d83a607da7e8c44b1fa145ee0f682968ec31d84198517992ee29541608a7ca2171f4c87b4a7b8d621acc53d42dd8d660b72717c11d2021312e70c8c4b063e38ba732c4b9229106b60d680a301c9079626d831280bf06148854017802e004c00581e51cca017a53fca7f12f20b0452b516f8b9237ba727c1d303f91a8625b91488d3f1a84349869f0d1645ba710ce211c9e0c7471a517780fa01ec0cd4e1b80ae0c5a1f3c5d9060e386c1f351758a2e087a8b9c087033545c67999120a2df13840f5516d89a613740fd413d83563ba40b2806b00d204ec09e802122d706fc0e2827ea2d309ac76c9167831a0a52881c4612206431a759c44b1d6640528b2c5170439458e01f852ca1e709cc87950f989b643e28b0c30708ee3fc47c05153a2a604aa8afc1c1037e07d28aec4e721ed1f0e0d082c70f861f648a149a1817226828adc30707c53f2e1398fcaa2b3051c10f515783060b9a8aac10907f9454e08b8414a2a3143c2a9514f84d60ac28a6c1c1038a0a4a8a5d02d0c520b043ef8656a293134c28050c58ae643128a3c273056145164a282c713e9450e35385b90c0909be0ef826ea283117c1b9513f89de43da137c26f05252796345869913c90fd617c82f507e93f660e282f90b5e127242ecfd903be1e4a42cc85d10be127242bc85710b2127289ec26f052943de14c90f693cb171c30d49d784de3dd2339c6730812100c4ee467393ae103c4f2460b9a2a0c7c68546078c1619cc303512fa25e287289dc11708260fea89cc14102c544de15d8629226b16e432b5133834623d2898c457086944be50d85b914213f467e886589ec70b1c4a1445b88b63d8a896c6b108ed44ae1358e8ea1e3043c1f24f119e2211d2759ceb308e53aa627790f099ab1aac2238472998b0cdc7544cbb9976331418e8cd4a253077c0fb512784d63b62892c435085e051476b4f458d723d141d451238d6a11da890c6b508dd386e0bd8380986f386c61b511f86560c94683511d86d63dda7a4c6b521da11da268c48b09123d22176c4d105d9446e0a58143076944660908296a22f00dc0e740018f621edc00287150002073288ac1a7082211dc7b5ce6701b13d363ce877308de11dc21c81711e99353609a8f6b1fe5351e6a383251a9943fe18b80cd04b9313621b845e949f2a8453a8299149d310e0eb81fc987b1ac487f42dd85ba1f643044c37989a30f461b46cf9886314c18e8c3a827304e4367511380b60fc418c40bf801602fa888c71d0e59441e0d49106a1f30e2402e8316981b43e4606510f8d161a642e784fd0c351d863b08476a1e31abc878510d860e0f9a885c19501c9442678a8ea70751441e35c8fa7075144161b48666a20718cc75e5101803602c287fc411214211da87ec1df052d43ee0ef87eca1f30c7c68b50f78bb61822769ced31d1943d60298e729dfb3bf423b50f3827e0ac2878c5db0afe1824877c7d30f7d43b63cd87b90afd15e612d8578a1d7014c18b50e9872215e2873c38921a143960828007012d438e07582689dbf1a4c3458ede95a712b45695075805e41d283dd08720f5082e814820aa04715d4811471f84621c7a830c4a320c142e621d90b8a15b01d4856505d806a4172806c43d201940560d190149ee306947b8416f880e05ba869c4d321a5431e0d190c69fef069c7fb50b3887e42ca83cc033039d188e16a8622836f06dc83c5053805a414a870c0310601437e2558e789c9310fc72450cd834a3e627bfc2c91efd3d1e0d38f469e6f110c79b441f8886) (ReplayFast.packedGroup 6 0x11d2896c1a72259395e72b8ecc8fa31f4467c823318f5498e0d98e6aa4c309f474751eb8c1e1052823c3831801405624784870a010eae3ba83aa9f67077c1314f6593ae3c5c13f8283098e174a7abc5e90fd9394e22487dc95a3069416180931ec91c6615c8f56840f08bc2978719040d1b2609982c102bd076e5688b54825f04bc0dc859d01d61c2c36481db04d11fd62358fb28e3f16a413d45df84be07bc12345dd8e6a112c31481331f220b0481686590fea40542ee85df0e3d05c60e98e5281c3166c076904681b7036c0b880e08c131abc3a087430fa61ee48f586088ef7063415843dd88e60f743bd8796a4bf02ec815442388ea1e1c2114ffd85723d5c0998ffca28f18fc8a3525d8a4219a292dc45d0cdd45ce10d808322e549662e6861ea117157435a908b0271495e35a8fa90271376621283ae995337646545255894e072a929c4f709fa1272728c69107f938ae25584a5095e3942700ce2b1c01494624684850a01493e27f907ca49b09b4148524b9f820582924cf070b2d025e0168151012d48a62568abd03a146ee2e69228a1e743cc62a815518d540de30b90e89c6712c481b91ba9c5738cc1e18e2aa48f03b41e392458b360eaa921c6c50b2d490622581a31dcd48fe09c8ea7234d3f6e2218fda9bfb068c6fe523d88ae0d2a915c1492455485601c9214a477154412752398fd619525c7cb99171e0f5c582523784fa0ac23e1c2990f8548ce0a58f7d076648ca91ac14b2467191415847eb8fd648c63a38e5e97b32f641e28bb6a45f135c82b522d8972174a915c145004148a635d861ca44f06541fe5225831e10da7bec14b1ef9488e22b842ea44318f4320849c8bd713542f5849ca43f039c81f521d8ec601e290dc1530ed214363c7845080830104734434187d22ef203cc46708c601e42868340955b11942308a6513c20afc556521984a2417a90bc507241e39b4294478ba41e1e2c908520d88ce118c906521188c6118490843a588c611942cd83a4a42b0204010521380fe0082787c46308ca0f0c2cd8f0f0f814846325844e9e1f3c3c1d2520f88ce118c2838338a41b01dc19d520b82a61142904c33b0f171d5c3c5520788ba45e2390c23f0e410cfe283833ea087104c821520588960b1c7a34f4583523d1288fc5c50b9643122a1c2d70bd21a8a29bc5370a85300602e920480b301640f5460b9802447c305520589c60c5a600cc0917fe0c746005039896240e22d3c5ab0b4e1a8a70ac5eb0d4616ac1fe4cc19982387c1e08e14a40716842cf86a2a403067c164809302bd47fe31384410ca547f60d282c51cbd47ee0d282b71cbd3cbe0608f2ea2db0b1c8b651f9896e14028d1c1a9234547de2f285e3093947d60e98288a31314ec8c44f1b8d823c6c2f185c50c3547ce2ad85829ea706947a95005a00a39fc7da4f539ea6037a8f8c5e921f504e635a901680e701cc09c51ef8d76199a8f6c6af202e1e643cd87d30f72180c8f5c67f0b09410e2f383fa9cab01048214c1d9caa30746d9832b1b1536de6db8dbd0792364a72ace55065a0c9c60b51e9822e04a28f3c3bf194d479626f86a2a3c7437428051e1863e364a858c4092161477e7ea82630aee07928eed0d50251476e81480211e32014413151d985ee0bcc1b9405780ae0c528ebc1a51cbd3dce0d286b71ee6397a88ec6af223942c62ad86af09de16143df87c50f02475a0e7c0332162073a13ac49904e9475e3b983e684eb126c13a8020960f12fc5838552a3a307d426c8500a383123c28051bfa3a247048df510d8bb210248864f659eca03828eac48f1c3546b68e38d8d1b7a0f6c650517fa2fe46b464e83d71b11474e241848d0aa543be8778584a36736341958c1ea35b0ef41e08c98a2ff36346d583c5194145e62a8866e9a9b067c16480931a99446634986870b2d420e35791ac9fff02bc0b44fa78b9a19ba39bc6b303523a942088fa689f313e42798eb08e4f0adc10086b70aba1c9c12a817102ee3ffa393c7271d6a1cdc39e82a702da3d52083c4f509f63ac2080c4b3078a420a001c10700060402269c4d320d543ce0a98157192d265e15d899694cf299c8bc4ee598f208a46a04e9189523a420b7c43b02dd083e1078ee489bb145c26e4d278966349a7e5c6b122fd29ee3578a7a84df17b41374f818c8a3f2a79ec5651f01275e2f689d688b718fc87943a38c72116a1a4c5f322310bc63208348817b0bc41d1407180e202f26b1cd6d1ac6358272ed1b32245358e18e8d628bff46842ff86011b81396e72d8f3d1cba08a463d51d1a37e0f3c1e88ca6a39f235c46f83991199473604382a901ea05328e5c05321a147265398975087e29c28dec301089e3bce3c6874e9c8f281c50882b912a5337e72383c519bd39c68de8e711de5471e8e38ca707aa32628e3c3d907ae364a852cdb91b360c746c64f358d6a429489040e5818a03922bcc6b51e6a160a26ec4dd0af13cf672d822b1cb929561f480fa92db25b452a4ccf999e3d52722cd6d1ac20cac6094e3786560c7c71b4ccf9e7a46921ddc3bb079a39121dcc3d307960ee466751c5a32e272a4ddc9c7127a0ae44dd4f0d98b6321c0a98cf4995b0f545b24cab9cc63c32654cca9195a0f0c6554d278956129469351c3894e12b42598e229cf7370c1ed8ca49bbb39ec25884b31b2537666ec83db078a)) (q (ReplayFast.packedGroup 6 0x122424b8553256610e445388ad08163cd295bc39318653d46619801d092e059c1108d2d1ea14ad617982f7014a11741b952b3814a4762958c08f0d914abe230846711750b9617a82f911b60b94956c68907f94aae4448e6f11a94aa62ea87a4a54f20347378816a54b1ac4208846ea547112421d929d900e37cc40c528ba516239c35a88eaa5171abc35888e498670b8c6195223906239bc41d518f803a125c349863b04420982807c2f705f2403a710ce21089a112c4654e219072111c41f4c33986615b471050838412092a756c11707ed390e2f383f49a9b0bd417c85db0bb221fc73788a899b3150c2f3887f115210040878ead08e130ce7108811197a228c17982f7115a069c8c78d4d06e6023c619884d015e20d472188b319b2112c3cb87012105390e94982f705f2330421f92229983069c94584709867388445682f705e6463c4088cbd114635349498373011e007400882f9044a02c46f988ab114e10ec6198cc119b60f147214c33834e02ec238879b023e036494e80611865353629085490a8a21344598d4d106a406e1b581689a9b112c6a64cd99f16406c66c52a19be622aa8c7c367231d4a7e13582809a9b069c35584750f2e1c0417b82f9059248046a68f01026222ac3128436a523116445588a70b7247fa8c7d2911c4216b422e88b3115a20440d38cbd11461164455901b0f36047c3cb87ad0c4e1aac45388b10b72463c8ff8369253a3fec426529d84723f0a948c43925220da47fd529b91624a6693388a8a52f10e423892938816229a948c835197a228c4088e21115a069c42680930b5a22c4358847525171e6c08f8fc2a447403c45550838d9205c44484e41916238b620890829c4332f41ca4e1f9156386617b82f90c72488a6fdc4591be532f62bb8cbc9bc322443138f7d115533664558df310691dc61838f7b080a1dc265ec2f505ee03441c646758cda1a4c2cb4181a5124a2c7d68d1f0302126424486751bc237ec65e85d3082a331a65eccd909fe32f26a2c0a502d1331e17982f91c3132f617982f51c420bcc17c8cc71c260f1c65e4cd98d822ddc6f98499003a125c179928702d24a440c8813f0c2e183c32386a3015e02942b69175198e37ac6a2929306d608bc70f4cc785ea0be466c831d1c5a0f146634cd99c820f1466c4dfb8cea0be49338dfa9c3338ec70c83c31c9537ee24c84890ba60bd417c8e6f003e06ac0b2813f04f60a0a6f0c675030237cc24c848905ea0be446e88ad11d237ec46a8e6f11124a542e988e7053216e46f0529585f2499a6fdc2f505f20e647168307071e22ea68fc2f90816103c20188e724ce235233ac5450ce932be35e866d0d2619bc7dd92990b2d19d635e866d0c76007424b81811f761a4c33a840b195e08843378df30726165c94b92991bf60fd468f929525254a6617a82f9206d4a4617982f91c764a4470c529783e63ba294ac227046a3522949c8551012212c42981a7217137de05783728ceb22b433a8caf815e476233ac89b0932122424b82f309220be442b82b71bd637dc1e28cae830337cc24c8489092e0bcc24882f505ee0be494988dd08c6110447486bd0a8a0dcc7dd866d011e0294057838f0c76206c42b88bb113602ec16681371e4e22b40d282b701ba060415a86e9021219d43b783fd07020c1c46a52939be60bcc17b840b088e10ec47186bd0a8a0dcc33680a5015e18ec40c885511324a3c79388aaa51f1ae480c8ea723f54a2e94482f705f220fc945844708762114807883ca5174a2441f840b05f24a3c9458e3b25230f14669528ba5124a3c41f8393100e069c20584710f36047c3ca82f51b360e3c41b80bb107e069c17982f505ee0be418e831f060e036441d808f1cde0dcc4188591059e39049458e38a51f20fc9448393100e069c20584710f2a0bcc17a82f705f238647098e031c162eac945838f106d4a2e41f846105ea0bdc17c830706ee20ec73784131062210c87486b10bb61a443d2842f083620f27f3c69121d137ce0a08fe698670bcc17a8deb1be60c7c619528990724a0e0b49287027e22540c788cb2516229c94486b9011e4a0c0578851056e0ad2945cfad25154a367e18f8521254a2e943818f014a205494188cb0282231446686b5034e023c17c836b01ba047c3cd90bb203611dc46788d107fe101c7dd8ec711854a0e17a82f7017202ec9415289814a2052338c0d10ce14a1e0d58164a50b220c73788c2a50722d4338886a89e7120c24784f3249106be0d78164a00706ac8015139835644e2940c38f180149fe15d918ea4fb10442058a76a4f7045c2098128a1a33f94868826288571a8c2159276a4f3173c30f52778b4e0ed293ac4df0be6415a3b0c6b509de10443b04dfd889237f232cc2bb0cb13c0622581a31e0149ce26f85e720ad49c62099056a4df104c842526d8ad6472a287c50f0a221a8a53fc54f0a7a127247bc2c311ed29a62ba849d0a2609822d8c6870b61132e2e784ca932f29fc4b7c99712de0b1c53449978572265a8e1c5a30769349e04180850a3d343634c868b0c41172e8e18d271a1a128468545c58b8a172c24e526b868a147a909c1c300a60bd401c9212991b144c64650bfa17e09fa934c24f00fe091a646d0ab043a020c1314c6398c6054c6465267822e179c20983f89fe302ec2028f3f1fe204e2932c1a3087e) (ReplayFast.packedGroup 6 0x157c2b084af07423312185c6b90baa1a4430185b31bdd0c262a486bd1e4a139c2b685ad197a1ae416d82f505f243dc45f877111b2045c1fe85df1c3223840ff8209113e04dc31982a71dde11747dd42558ada16b465e86b905ea0be446088ef0402223c3b890f711b6139c08b92ad0b2d080608a81df0f26049a0dac88f1cde236a0b6c439089610f494e410b8462158a071c2cf05a2218a060cf950013038c4598e1f00e2219c0b688a301821594456810b106a068c949846100120b4417a82f9026a10fc23887950ede3cf436c8307021222a41c983fd115e179c720416d87220022085c009036a038c45980090216059c448410b80e2219c060856501c622cc456800907264ad445785210aa21ad442682010e4a0952004c00911590246913838c8013038c459810b201e22ac048808f00e200244578867102202e400e8497034e3fdc06e843f0dd220d475a80af1d86087c426820102d9042e048808f001222bc408807110ce10e47fb88ac812322b400488af102201c4433810b08723fdc07188b30122115c4554091902201c400488af034e219c2ae84390af2024435a8f291f52038c84684a117b61e5475a87cb099e3b0c284878511661fe4174845d1d3220d4315879e82db3ef4448410b9022069c0388867001222bc2ae91d90a424a4c79d40919022069c00488af0d6a01c4433855d017210e4794908d21b61e6c08f832501bd00260388867102202e407188b305a21fe417482f505f215ec35e83790a8a229c0b6843908ba115c41a88ab115a067c09a846306e20e3c45192970f321e543cd879d0ede1b6408f838106fe0424184830b060e0cdc19a88a908d639bc1fe887f0baa1a4434c8cd9021622c435887a90c56106c2ee80930122213400487b70e12093c23c84ed0b760bf40e384b48bbb0bcc17c80d9063e320a1b8c36902db229c07188b30a8a0de40388867102202e416882f505f2403c8ec88ab115a0e3c23181a70876228c0b69293106a11c409a87950ede1b647dd838102120c1c8c6416d811e204407188b300e2219c00e8497015e087c4268fbd251a080444840e382da22b40718835087210f4950416d915a1aac038886706e2204405c81a708ea1e6c08f816d011e03720b6c8ad0d560dc440881a708ea1e5445385dd02d9092e111824a8bbb22b440881a700e2219c35584610bba0b4417c83790f4a0e3c2ea8d4d11461e1c4589161253105b645686ab06e220440d384750f2a3ad4038886702da148445785271d8621340ff81d304990dc60b68521115a1aac23085dd00e2219c16882f305f21ef41c988af0aba0dc41c888a3252611bc7a687950f521dbc6a68f3f25351ef607180a5106905b607187bd02da060445747bd86f205b445788ad0d56118407188350bba01c443382d108721ef49488653116216cc5d587950f4a1754619c6c109fe186a5d5c439115a1aac0b688af08ea069c1c988108f7b229c21c8379115a1aac23085dd00e2219c16887e90fbe1e743d2846f0baa1e1e1ff840107ea22a20b6c8ad0f0e10e403888670aba1aac07188350bba116445588a70b0615e479a87c50f7a05b439d87ad1f7d1e1e45680e3106a37cc455843d0f0e038c6a288348f0f01c4433855d1022069c2bc40e381c622b22eec2f705f218a46f040e386f2038c45886a71a9a01c443382d105ee0be423081a308964a4c23987950f3a1ea48168de086f301c4433855d0aca22bc1c788a286e301c443380b9018220440dac3911145038e456844b03461aac038801905e6124417b82f9114e038c7be889102660b043149295115210042398ee70f2a1e5c39a87011f3a42dc13383c707b63c5c6eb81eb10fe0a3464740e3914e22b417c88ab2532028e22581a30d56100479b878708e501c60718c33014606d44598379112218a441a813306e24adc45786a9197a228c2ad84670ff209441748bab044a22b40d1844b1d763c443ca87970e6a40b438087ad1f3a175436485dd01d600b443f80711fb92eae0718c33014606d44598379112218a41b892b7115e20d442685271e0222b21bcc0e31866028c0da88b3256e22bc35482f905ee3df44558835088a0dc41bc884d0a4e3fcc3f4879d1f1622b21bccc330146038c0da8371116620d417c82f71efa22ac10480a7115a092c0d1852120190dc661980a301c606d4459883505820b24448884d0412074c053824481c730cc75f8e1f01c630cc062837906e23dda1bcc0a3106a22b40718cbd114630cc09a843f0346148423382f305ea0be494984710f2a1e846258545115e156c35a8f49187e384c5d58e0308360de418387a50dfe22a42ea9154987f10fc17a832b063a01b461f4c4b887e068c94984710f2a1e1429082f305ea0bdc7058e290f3e0c7433d8e391e92164445740e3914e3dbc45680a3106a11247b68c33018a463c45682f305ea0be407183692526312c3368fbb0d7643a27b7cc33018a3dda7b6cc33014e3fea7a8cd2d1edd028e61980a3256a028c2a88f50814730cc0da8cbd114622cc95b88af0ab637ec45580a30a4222b421e92931e69028e61981b51ea2028c8ec84391bf622ac45992b7115e1aa465e88a30ab603147b688910c520b3423382f305f222b4453840b08de3d343ca87a90f0a35343ed929a9ea330cc1c98c33036a21347a888b3115e149c65e88a30ab6)))) (q (q (ReplayFast.packedGroup 6 0x1e643e9913f018118ae2ad856510ed0dc617a82f90bb2176c469413185ea0be47f3406391ce118442f879500c64a2c4758371111a04c4266c7a50baa081e3de82f505f2042a098c85f0f361ee408f87950ede239c467813111c210ec03188eb06e2200c17486270c5e18ac1038cbd00e222fc3c1881f234a3f0c7a390c1211a08e426684a11d311e0e103807102622384319889f0c4e23bc42f87a10e8e018c47584990912125c24881671086407c7a88858840f04c44708633113e18bc313885f0f361ee43ca876f1d6a239c467843b00c623ac1b888030f7a21e465a800903523bc44548f3b0942236440f8391117e1e0c1039092996b21e409888e10c66227c31388ef10be018c47588e71006236475f881e91b31ef41748e2903b9223616582d100e221e242fc8e7119e04c4470843b00c64a2c100c7bd08dd04c60988dfb108504c646788e71c3223bc17c82f71efa227c31482cd00c623ac1b8928b08c21ef417a8efb0f2a1e942ea810ba1d212d2031c8e7119e200c3de82e905ee0be42bd80631efa386444f88ef0d5604c422c884303463bec16081330f2a3f44759873502163e42098c8e700c6386447788cf088e126424485d305f20bdc3de82f5085e3f9c6634063871e22fc100807110f2159416888e1026223bc31388e70d56018c467843b0f7a126424485d3198e118417a82f908de43a49548794840304c447788e70f7a080442f8e0b0726207a100c8e7119e238421d87bd1e2a1e5c380813111de018c17982f70a920dcc04780af10860b1c859413180c6239c46788e108760e3c45f87bd05e60bdc2a283730726023c660881e80c72384098845d1086030447388cf0876068c46c879b023e1e643e985450c921ef424c8489092e12441c98cb5058612d442c881f11ce1ae43de82f505f210548748e6f0d3222340318200996b239c467843b0f7a3bc246cc8e70f7a11c2098c8e7119e238421d838f117e1ef424c84890ba623bc22f86270726207c09890b511b21e643ca83990f021e14210817522b504c617a82f91cde223431388e7119e10ec40f90b50f2a1e1465a8421026206ac665c36902c132d647390b50f2a0b3c31386ab071e22fc4738461119e1ef417982f505ee0be41858cb5078e0f147078e0906ee1e9465bc5d521d132d646787bd06160e3c45f88e708c20bcc17a82f705f232d487485d50f4a0ddc65b83c3199532d617982f519920f0c65a409185ea0bdc17c86910d260242303c7bd0c0a181c2ed8c829d4f14842a8854510b6390e27785809c831e543b787990f024434183817b06f92af617a82f7157938f635890c69c730c7464c41b585ea0be42ec81b49c53069c92b4e1f85ee0be43d2902d0c4e22aa709c1a71da9382e35591fd1d4e405a6f7ccf51b5636340808ca09bc309ac13f4dd780da30626ccc8c1197a21ea6a6c1871cd5351e038800910f6409c75588ec9a8b15948b04d1f85321cda688c79508dd1e9e66b88b10f7a229c27787a699b33eb40044cd785ea0be42ec85db2555228e05d80b911451dfe160877e998b0e4c44e488185ea0be44408e6f116d324617a82f9254d323e35887bd05ea0be4302900b036b176c0da4c8389de222a625c2f505f2218c737886c987f0bd417c85d90bb6488a5d5c7bd096906be09f81ae91a7234c737888697430c743014b419e4e0022459c55b199d204635c86ad11d11ef645983ff10222e843de8b409743100420388ce9683230c20688d8902322cc1ff8e43080a204255ec0c7071922ce68f88ca91630b2c168807110e122be1c888ad91760c1c79e48ab91ba3df444d48a98d6e1612453c55b0aba228e45d8cbd10e1224622e883e910b20fc44d81ab1e4521fe0d5816110cf0634094484d85c6002241accbd10d5204668f88c28ff3157445e415d834204d40ae47f78c4e1ab432b47bd85ea0be475647238e463e723cfc09317411e4e41f8ad110351e1e0c986a28ef712cc88b42938bd20a4a2eec5dd1a111c96038886a896b12d41bc82f305ea07cc6ce4709a04e00222efc27d1aad12d625a82f919e636a40808c9e8bbb344418e8d208af30bcc17a82f91c020c7471e83c31c99158e2fb8b40896b0bcc6c5441b85e60bd46ce43f580520e862568abd03990e06135829305221a443bd437f8bd2493a1bcc2f305ea36621b8c55d0ab622fc65e8878866f1a44343861c86170bcc17c8c911c3a335c1e28e3e8613007424b821f23ae0c2418588610b9a186c197c6910cd10c2e0d291fb05860c2c7cc887b10ca3ef4417430b85ea08e41168d468613007424b821f0932122424888ef10f2216486691fb0126227c7de884284030a2c00c849103d616b4100874900c209560e981f4840321ec43c86bd21ee0366273859680c7069c35c84770f36047c3cc87d3197a15b42a485ad00c6080412a8f2509ce43dc45f8ffb0176023c06c4255997a0bd417c86890d7a23043b888db04aa0ff409183f48403018c0d386b908ee1e6c08f820101b2023c2a48ffa840315b465e80b301763ecc440410d811e3fea031c0610ada15242d68cbd034e1ae423b87950e6a1e643e9806500c6095435e8e191e4a139c1848201034e1ae423b87990fa60ba417a82f9111a22043fb8887061604343978884821b069c23b87950ede1e643e987810ebe0c1c1f3910d2042465408690cb065e) (q (ReplayFast.packedGroup 6 0x117c16642d185960b4439242cd85f20bdc00c88951efa231419a843d0ffa018c17482f305ea15841bb85651c0638d443585b70b6a01c4385916d0e963a32101ccbd05ca0b44435418d8d6211ba0bec5db0532181209bc13f250d03a610f8fbc80eb0bd417c88971cde21f200fc6910cd5006600c807500c603a441f883906e2213200cc0e902fa37cc00c88cb11ba110409b401982fa01d4944806301d21a9c3148499091200642e9829f0f7a007c00e84970b72111c1b8820300e209ec1118dcd1a960a84185417d8872018c07486a70c520b343de820302fa0424465888308c206320bec43908b205f403180e905ea0be409b839f0baa1cba1cfc439073e11843538629059a1ef42eb439f86e2002403882f505ee0be42aa839f07520e340ca83fd0d123c7a1d4c62b0ff221a21cfc37119b10c2e32b830b0fd10dc631481a924fd04de07480630b7218a424c84890032174c17982f519ae2374231813706e210847b0839f11ca0e3c45d83a906ee38241e28cc887531a9c31482cd0f4a1f7c89b8cd8873f16e435387a686e3335c3538629059a1e1439d87df0f5244dc4538009204e23920c6c2e5116a0c2c3a287a90aca21ac03882bb03190c2e3ce846e85cb1ef465e8391071e21ac40a88cd0272157475e420385ea0be4100ce6f02fb1ef4097c415096903a603a801900c60bd417c88d1108a03a473788db11d205bc6fd88e281d3006447482010032223c03a884501d2018c0da88d1059a1184358820311c604dc21d817d0f2a1e143d28f6908420b944608cbd025d0b961cf850b087605f43cc87d3100a0ba417982f50aca156c2b0837710f623b403882b70532218464785490b760f0c74c8e068403006403a88451bf60802101c01900ea37ec4224201803223a400c88e308c6223c03a884501d2018c0da88d1059a1ac421d817d0f2a1e843d2812f0e8e01c40c6c299075104be097887a82fb1ac410040e985ee0be431286331f8a238a03ac499091200642e980630f7a0bdc17c807511a203a447486b1034611cc3ca87a10e8e05f4312863311c610dc0c6820300120c2c17283df0829080e031801900ea23a40d187bd0d62234407484730f2a1e843a3817d0c4a0bdc17c863311c610dc0c6818305ea0ae41d48299111e04a4737841482fb1cd43588461036a04cc16687a5025e21ec03882b907520a64153888f03fe3f5a097c5650aba23041c788ec81d311244744075829e38841b880750346232a03ac075255e0dc445a810900c61a9c097886b00e205f41b880630d4e1ef43d080e882fb0b04918412f8c520b343de85650f521e74074c473119501d61b881090582018c353862902660b341748cbd07220e3c4358815119a067c05c855d099a05f4342914b0e0a1cac39c85b702be1dfc76182571f3a01d401680e9040604bc7d844cd8f7a1fc446543718932122400c85d300c60bcc16085b905f232ca00cce19003105362778e7482630bcc17b85511bed042603182f505f21e0a00cc0630f7a042435e801911ba1ac409884b510aa151c1c98819034e11dc3cc87d30e12018c46e86b10f7a0bd417c90e9082a1a64737859722ba221a098c6b1071e22e40988393103104c63de90170f2a1e8475a874723f601c48d7886e8033042414f801f003200741c78393026201c400480d305a63c9c5d5814d082a06cc399413186e20e4c40d85450d7a018c3de82f305ea0bdc17c81a502620dcc44882b9096a10548748e6f0d32222406c82dc826315141b486bd0f7a12d4098866c86e30dc43178839087e030415c8fcc86e315141b8845d195e2eaa1b8c43b00c605bc358838f0a8a18cc23186bd059a1ef417a82f90f7630fc41b883b1cde20c41b88071105e15942eb43718d623c543cc87950fa61e9487b855501b1042603187bd05ea0be49458109119a239446f816f0876235c737888b08de1e643e980c10bb61ef414c91090c0a0adc15c85b310b6481c4204109a516192416680630f7a0ba408488c5100223741b88461099a22e465e839110de20642ae81a7027238a484587951e7613a427587a50c5a18c474c44cd88c20dc4166855b099a1e9431686310dfe20f43ddc0c10f7a34c237fc55b100219245a087bd23161e843a3879b0f7206a41748e5f1e76161415b84e909d63a62266c7bd0f2a3bec8c58b411079042694582cd00c6118c319810919ae229c3d287bb0999160e1cc90f0899b229c88e4109a516018c3de81090b060e44266855b0aba22d4434816f087601c4440829921511336945806305ea0be426686ff0f0717642ed92848dff0b343de9103107218be22e9282899b4a2c3198463059a1ef421d846f099a1e522ebc7a51a21160e3198463059a018c40a816f087632442ed84230f4a1e5495244238ab615744098cbd1015042609b863308c60b3403187bd034e04e43ca81090bb242e421141098f7a04e43ca846300c60bd417c8109118639bc44185db08471e942ad855d106a22d2084c7bd02721e543c281a708c6192421d842308420e7c08487ff0b06176c3d2855b0aba22dc65e886c8b071ef409c879b0f721e540d382e910061e942c1908d0bae141c27585f91d3248fc7148071189504263de81390f421e540d382f505f218bc40187a50baa0ff408486ff017202ec3c148038ab615743c1c881197a312a317c7bd0272) (ReplayFast.packedGroup 6 0x157403140918d76466a03ac7491f0a1f2a038ce670e91018e0ec8256803317a414b40098122036400c806307264a2c47284ef114e01c403187bd05ea0be475f84b5001210544548e6f0f7e442c444401980320e4403880630f7a1ac40608837116a3bec3cd87b901c60e4c45e807509de3afc7a88009075222a2071c07100c614842a28e431179030603880e30a8a436420d82f505f243a403880e300323e5417a82f9082a39bc34485d500e2151403186b10c761ef4004918b0f321f4c06085b301df0d9c33540c18f7a0302071c0630d6201c400c863b0f7a0bcc17a82f9072601d475f8f51014e12d4004862b082a43a47a68e6f0baa1a243eb86690b66030630380c10c0501d61c980630d6201c400c863b0f7a0bd417c8bab082a43a473785d50d1201d421c818d0f321f4c7ca80090cd204242d9860701c6030614c8c8280eb3edc0384019872201c470c801900c61ef444d88331132224c71e87990f2a1e043e9876f0182331400c889b00c61ac43de855b227e0f9c03a40d9812201c400c80630f7a0bdc1d1839102ce4ad41c988951136226444e88930a424a2c21d912109de156c876409181220364038801908ba04c409b884a81b308940a7807108ba0604038801d092e0e5465e80e901dd0246048880701b20d9c41f80630f7a44b43cc87d305ea0be408581098d321a240388019106618ec031883f0d6230fc3de86690b66180c27384ef0b2e210206cc83f100e018c3de912d0f361ee403882f505f2036425a8ea71f7643a206cc83f100e018c3de912d0f361ee4038801d05e6004417b822501620dcc29085451c862102048c7bd025e01c403187bd05ea0bdc17c8e6f022e0ff42ea86890d321a44048843901b24a2c1b38395071a02cc0c386690b663e54093800900c206840848c83053242a47a9881a82134a2c03187bd0c061f643eb82990f3a2224890888a81b3024417a82f9022e0ff434886990d12175473780710a8a0da47fd80c100e219a421c85b301b2038e0d080630d661ef424c8489092e124430187d70f3a0634444885705860b72048c2f505f2045c1fe86910d1201c404885450cd9024617a82f9022e0ff434c868905ee0e5465e8091071a063c07180ef8032018c3de889b113a203c168886481c70e5465e8071003a125c768866d0aa2087a038c0e311d2038c077801905ee0be40388441115501c610080ef00c616e435380e30212119c00c87bd05ee0be444d88b119ae3df446e86270cae1f943ef87d31c3e450c2b2887100e20a64444826b03be3c12100cbab01c6006424c8489092e12441008009058e0b1441f8857015e2212100c2f905ea06cc173868921d1038e17a82f90402038a0dac26b1ee9038e3de806301de0b34223818d0f321f4c00c80e3036a21f2071c7bd00c603bc1668447031a1e643e980e3036b176c103914281c70be417b8f7d0f7a018c07782cd088e06343cb87ad036a1ac4443862723fe195c29080e300e20b1c1628831109202bc84140e380c61ac416680ef0f7a111c0c6862717561e74084846705ea0be407188630aca32dc3d442cd836a018c3de80ef05f20bdc00c88a11efa238c21d818d0f321f4c64782f5040e223c73782cc840f0a6442641b58f7a018c07785b905f20bdc00c88a11efa238c21d818d0f361ee424c84890ba60bcc17a8207072620841668e6f111e06d42fe8ca8859b042407784990912174c3de82f305ea0be446d8415060e38020dac1b523021ac414c8d46840f1ef403180ef05f20bdc00c88a11efa238c21d818d0f2a1dbc3cc87d30f021ac4084837505ea23b41ca855b07ce236c1038e6f0d124024447913f001104260778063021216e446082e511d1042600c806305ee0be408482cd113622c466b88e9071e3df435388e511ba229c27784630c4e39d2166c10901de126424485d300c61ef417986b105ca111c0c687990fa60e3c16690d90af23872172ccbd00c61ef443d8391071e208447682d189de422a166c0630f7a0bd417b82f921d210542ea86890d3239bc3019143071a320c14c818705ce0022084c0ef0032018c3de82f705f2230444988bb0d4e3df42308447031a22e43cc87950f2e1e7431387810fa61e143d691ff021222042ec8399029b0f940ba8f0282131a9c3de82cf0bb6180c3d491430afa0a6438488bc81df006403182f705f2042444a88d11efa1a9c46284630c4e0b4407788b5197a0e3c43588cd0aba0532077c8d105ee126424485d305e60b3441c928305ca03bc7078de506ce193470640ef85ca1ef403188d105f20bdc00c88951efa2314465843d031a1e543b787851ec205dc1be8627083a03bc23186a702120b443d285610abe1e643e987fd05d20c2c2db85b50e0e1de4720830e8617018c46886a702121ef45d042e591960b3441c87bd00c6234417c82f7003222547be88c5087a063423186a70f2a189c08482d10f4a159443580712506156c46685610abe1e5c3d687fd093212242e982e905ea0ddc1bd830b05ca332403186a70ffa0ba42db85b50e161d2c18090e1005644541c9881486170bcc17a8e091bc60d9c3268e0685cb189c353803505ca1fdc32982c50a550b962db85b51da50b3617c82f7003222547be88c508c6018c46886a70f7a232c21e818d0f2a189c08482d10f4a1e5c3808785093212242e9814f1d12))) (q (q (ReplayFast.packedGroup 6 0x239442682f705f23df444d87191bf620fa00ec2f305ea139c6eb4005818200243de801105f2499c42682f305ea0bdc35c8005018a306409784e723161e6c3dc801d157a031c0d685550b0a23348e788411efa34c444e401d8f7a21340d480c5227a04bc060800905f2499c17b801d239e3df470c8dfb12dd00763de801105e60bd4062884d0d72462c3cd87b9023e06a460c84e7025e029c0028cbd08c2007424b82f705f216142c0867f0cf615542ae84230a42080c1c68399016621bc06e8f7d011e092a062c005197a030400487bd096a0bcc17c80c509ce185c0368e71119a2054845886a818b00141c887bd109a1ae48c5879b023e01840028cbd0182031440e874910ed03163de884d0d720bd48c5879b023e018400281a905ee03142aa84231e720e32062c7bd109a1ae48c5879b023e06a400880611e761484062810d01b5031617982f5102a03141b492a3214903167fd8010814f001465e884d0d72030400482f924ce1ef417982f511ae21b48c5855d0f36047c3dc858509ce3064030806d0e92205a002c84d0d7203043de800905f2499c17982f523161e6c3dc800511ae22dc2ad858509ce30640368394800b030400288bd0f7a21340d48011072a06c405380c50a423cec1d4806d01c903160028011116a03041ca80a702160c343fd82e905e60bdc17c80c518e231cc6368c7b07320e6c17e85070dae0ce2062c2f301821ef40088225072a029c17b83730872035445a884d0d72462c3cd87b9035244f40628d871b223ed428390050eae00b43d887af07b9031600888b501820e5408588bd063a16141d480c52111042e17982f505f236146cb83c5193500163de884d0352030435c8011044a0bcc17a82f705f20c1c6a28d951b0a365c1ca80d5014e31bc03b8031012a1b7c37386e5000a1d5c3aa871303762e3469d8ced047e367c3968399067d030600486c10f7a004425a82f924ce213417982f5072615241c7810b11aa232c45d881b060e02ec0d28d851b2e03041e181671b42185c792410b80121b043de884d03521ae48c587990f361e0408f810b0262030405c80bb10d204fe27f8f248263213435c81a900121b0417c92670f7a12d417982f5102e204c6a28307101636146cb8f250786185c6d040c180120bcc17a80df00c20302085c84d0d7206a400487bd05f2499c45a88c31ef6351444191f110d503662c88c18814b17a40484011909a122424b82f305ea004409885530302063405282c501b22394036810a81b321343de919e814b21343de88e9035203640d8913d11420b0c422813f014a05820c6c18102622134008881100121ef417c9267031a23a441088db11da3fc47148d98831b21343de82c5031a467c40d418d909a1ef48fe87450e861e743dc901911ca229c86141818262004442680090f7a1264244849709220bdc17c885b10a2215c4309267088e06a442991211de21e543cd82bb058e1e1408f884b10523df409f81ab10aa05841cc808f014a3c0c75788088263004442687bd0932122424b8491030204c4404885110ae21840d2844719aa3bc43cd82bb058e047c4258829027e06ac0b0838f011e3f0c4274181801213fc17982f51bad04c6008884d0f7a04c4474882103524a3c89e88a1058621140b6c13f035604de6659286826321343de82c50262206c0b68ef08263002427f884d002220443de82f305ea06948fe87450f3a1bbc80c88a32026037a085c527200d0046098801100121aec42687bd05f2042c40e881b24ce13fc1c7854503521ae440b88131a8a3c94405410b80120bcc17a806d0182002417c92670722004442687bd11ca22f408588d703521ae46a28876826321340d280110f7a04c442d88e5251e44f444e82c31082117409b41318a8a04c20b3c84d0f7a1ba408f876f0f36406446a88ad10e104c600484ff01d31aec8ce8596818313fc60c401181d221340d280d50d6e15ec3de8131203244f43cd87a10f721d1c0088521205e46948f98555018211741b582f505ee3964071c38d072903060718cbd109e0b0c41b40118f7a213480c87a10e8e1e6c08f81a5227a035400486bb0c9217dc00e8497072a32f410f80111cae030442384e706121d22008c01d092e087c3de884d20321e6c08f80d50022023c05890cd1f7a211c94788648263229c4518491092e122424c8857109a069406a86b700121aec70c88dd026201843c980df08ba047c37787430f8a47ec8d2889b0a423eda098c00905f2499c46a88cb073204be17982f505f2306c6cb831f1b1103a62bd884d0932122424b82f309220bd4074880910ae01b408581a90182139c60c40e981d2206c036810b10e2002417c926711aa229c42682f305ea306427388a90f8a1dcc457410b8f7a01b41bc80090d760bcc17a80c5231e3ddc60c836b0c2e4412074c57b00121aec42687bd035244f406c82c301d2042c062918f0b9a19ac1b3866882171ef442686b723161e843a381a900121aec00e8497043e042c7de863b01c615742e6925d1e75042e42681a900121ef417c886524ce34b444b8abd1a8a224a074c01d092e042c40780e9100d042e65e80090f7a0be4409881b103a499c8f89123102e20347e48f7a821308f40fe40e3908e407c41740d9856e44f2060c7bd0932122424b849110ae216c42386b90aba11dc79988a880c7) (ReplayFast.packedGroup 6 0x104c30e471d8e3a1c7c66883d519711c7e1de83bf19851c768d58cdc8d4f021c0cd45a18c520b04920459f8ba61a8c2cf85a10b1a16540de46a3a382174a02dc4ad0395012e025805a89b7012c26d465580961952097c04b025d04c602581308a1f012c287442b809610aa34dc04b24ed1a3602590028c47012c8b945a980961c7a2d3c04b1c29150e02591e28a57012c8bb44e18096169a23ec04b24050166025805888db012c2a1446b80964372234c04b0c45108e02585a881e7012c07943c380963eba027c04b009d05ae025816a8763012c27042ff8096108a175c04b1cf909a60258e9e837b012c351419b8096066a0c9c6a72269062e02581c10cb6197c29c84e107cd03563c7844e809703543fc87fb1dd6012c0f98b2915b608dc5c040d5831611b42358eeb210a1fcc346869b15fe2dec01a831d1e12186c8438bbf078a03b457987f0812b0f6c23e404b8316064c5bb87bd00961fe404a80d506ae2f4a06ac18b0f7a2e1c3f9804b0ff6062c3de846b0ff2025406a872d0ea21eac25581bd08fe16fc2fb8414837b1fcc02587fb03161ef43fc809501aa1cb43a787b303262ddc3d78357172503560c98b7706ae2b9a04ac7fb01aa141c04a8acf15e21fcc746874f0f661ebc56f40958fe6444404a40d58ff61fcc5778b1f17d2025438e8e8c812b1fcc03b803103262ddc236809501aa0e541b3857b0a562e02025c18b1dd61ef43fd846d08d642143f982ff00962f1c1ed8b0e80972e1c3f982eb1dd611ac234846d07b60f0c5818acf162e200477183b1037a1254073801b03e20d4c57c8b1300960a3403b8268900b0b1c7a247f38fe62d8a401c40515212006235846916011ffe2ce828d21c639dc83047fda28e0f9a3fdc19306d22dda3fcc19306ce2dda3f9c19306c22dda3f8c4a520b91f9600d82208fc71d5c3ba8b448fb308ac59e47d7867e001c92247c78e2a1dea34ac4a5006a0c020c9c69503261f5c23585cd082910265dc877a83271f1c3ec819308122dc20c9c7c7032611a454b47d98d2a17343eb47c78f8e0f0457f47c78d2a421c3ec87c717491f6685186948f8f0f5c58b46958d1a1a5421c87d70f8e199a3ebc1930fb21f5c84d47d988d203143ec843b088226523ecc469018a263c223898c8f8f1f643f183d90f8d1f8e59083d706c62eea3ecc19308721a5434687d70cd6426a3ebc19308d21f5c4c089828faf11a4225844515251f1e59083bf07aa2c5c84e8b0a881311ac208819988122a320c5c18b033204a23dec6171e11064e21c8193250d1eee0d48cce8a6f17942f186990a6e16b23d8c40d1df51ea605d8faa8f4f1a6434585730ade1dfc30e426fa252077c13781d503ae04643c9c4970c590b9e2f090f0830306048b382950d0e0b9a3c3c5350a820f9a3c1c5390a9615d23bfc5cf0b8e0f9a369c4af07aa192c36987c08ef3024c7fc473987fe1cbe030812a8e5706ac8ee40dd834e0372392c6b50b091b4605c86d08e131c049004707896e154a02dc05b219d1c160a58645229d0ad604982b482c715f40b1451d8116147410f46ff83563bb40b046f1819e008236fc62f04223d741f346d7a2363b62368c1a71db91a162cb86598d321a2c30d465587ce05ac28046338de2447226dc4db23c900160028a688b8b00142e24631800a29fa317c005231113ce00284f28c5b00147f4462b800a494a303c0052429181600292208bd700142f545d7800a49222ddc005245516ae002924a8b0700148ed457d800a3f02083c005020d13e600284f88af3001478d4575800a47da2b2c005223d14de00285368ac30014655455f800a3b7a294c0052321142e002909689d7001484a44e9800a45ba13bc00504ed005e002801689a70014717413d800a04f2266c005218912d600290d284170014105449d800a408a24cc0052021125e0028574892300147f14489800a3c1a239c0050fe511be00287e28847001475c441d800a3ac220dc0051cc5046e002811a8043001401043e7800a12721efc64b08f109a6368826887bb06443c342e1834a0b82103c6ad040d06ee16381ba87a71ab432c43bb8aba22a21d4c1a9247d0e7e25c84d2800308ac000439b8d72462a1bec5ab1bb10dee2b68fb286f318e48984377894e41e21b8c1a5234d046608c924c867300148b58f18866b069c7b5430f8d6644fa186c4051a89000625680008617168c83d430987a60eea17cc6b321ed0bde255852885eb35e41de8d7285e731941138c5a85d33d3c75b8256852707140e0829285cf061417342e5822e410a16ec4e703f10b4605d8f52859b112c7e6424b834a22ca103c2bb23ad080e22c9138840307140e08f04837711143fb41b18d52149c32a41ad838a070c785418d8d663d4a0c0c6910d12455c158407180e240620b3c3e91fa904c630786150d4504be2c585932405042e93a87ec81cb12cc2528cf6818f179427240c5888611342248ab2818343cc70840a7832a04a200ec6b92345004608a8ee0801317842c140058182004442682f305ea001447286b7114e007440d80090b0a139c60c839500c232f4438807503b245f2004c009000a007440d88a3109a069446582f924ce23543e280a70dde237406f839900c204ba00ec0050012030447288a7109a1adc46582f924ce235400e8585014e23741cc806d025d029e3e387470182)) (q (ReplayFast.packedGroup 6 0x20844ef89c7058e24f2435c6b50d522a7a425c97112f51c764c781cc81eb16ec21b40f181e203d2376d19710964712347c6ed0e3a0f6443b45dd90d617722a9c69d0d1e186a28cc4bf0a1e196c2a945158a2a14624b9c973006a00c462a4a5585ae17a428749f78a9a21124c7c037131d270e35d884493731aec335410387b6040a4c9c51b026112662f48498931f00bc0198c568c7f014c87343cf9b06325c1ed8d72855b18fc88d82ac879736dc1e58d8b07aa36c21e5c3cf079636324c4c96b13120aec4ba4981831205822ffc4870aa517ee2ff91a11ada17ec6b84979892e098a4b9cc6d005a326247acd6718d235946b584191929062e2a5818a856b0b0c15a48cd878e2332053c187014d00168b580048b5745ac2d547d9895a1f620bec6b302f918b6814862c89d717cc275449da2d61272237d16b08dd18fe31f88f4907308f48b147f38ade1fca3f8c23f1071032606487f08f631ac43d84787a2d61e1a4b7c53f0a6625a68b583e6876307641d840e1878e03823cfc2c30f3d09de0e282768933453424c455fa2d6157a450c8a11af5247e47289cc8ac345ac2b049199f961aac5404295852a07041484877878221dc70b42138426092207ac0f5033506660cc8a9c91ef09c415648f584e60aba459ca9f14ba0aec5394871892a146c45981bc8ac312242b044f989f222aa376cef910e21bb438e4803881610444014579820e06f2074c4ff20fe15e407448ef9802135c1a4831291db12240de48798d7a076434b81c110f11fd63fa81bc89e71b0427948eb8d7a19b246fc8df139123a66748b651ae5239e16089b891b32364205840f13dd23964a382c713ed238e15c89c291c300744f748df9ec627c246ec617051119ce1ff86728af315e446dc5e501210ec634b83b091b3277420889d8857b294c15e897488330f0420c4149897e174a0a3c149028e191a46bc47d0ba523562f784e491a731b467582291a71234621d898e919f120c24785d2919b009c07048cb8d321fb2214c42908bd22c628d821c915b22b44588969057e25f2462c51b0379230e6af8ce7046a35ba460c6c109e61df42cb861b117f159c3bf48bd8656308a45dcd7f182a0cac6b948b99a6a35bc1178d5e916f31a46b782391abd22d672b8d371d9922ce26a85f491630adc1628972915f31b41168d38915b0b0c16482bd14b521e60f3887891571af433448a996a208bc5be48a798f208b46a048a398f231b418e8c6e914336d411a8cf2913f2ff4676831f19d5227667b8ced063a33aa113cb51044e2c92179d00105e608cc1168ce090f314cc29f841d10f11f463e88ce918d608dc6c0489b994638e464d4899806a321a44bd05f07190a5642c8294912b07cc82448938d623bfc80b45618a3e0f9a02cc05903e9028625b888c8133457c05080990ac10206040838c80b3136402c48918d321a2c30e488f8be6134a436c63f0c8618aa134c2d5037a09a4436488b8d22222a446c50f0aa5222e28f885891131af42cb48878a9614e442c48859d1e3f52441c4e11dad1a1636086849103012c18c47c38bb61f0a43ed125075d21ee25381ce90f321640de45838026160a236c6bb08d919e6259867890ef0f5c38e48718e3a0f6c77c486f8a2221b631f83e68b07002c2c147f58fea17bc1f34275883609d2435c86b1a0e0c84685486b864e0c6c68a4869923a249c14c891890cb171432c48638c860f9a430c0f31dad217e54e8aa50896261a42dc999088e264a42cc5f10bda0f9a21ac5bb0869146628c81bc90af3014690832b1a11097e646825e90ab144c1f34853871e0c5a428c1070cd915c62b8849708b60882427cc311b9e0c7c6e8484d8106034a425c979057a295a424c8491bda0c846f1484986360c9c6fa4105a1320412423ca55025121162ba861a90870acc32187fc908320dc3488090907f01f4058483d84e23b6241dc18f030e058241cc4c3214d20a68b586bd0abe165a40fc829103d0a3e0ec869708460a3c28783e6906f173441ac6bb0cd120ce10b87fda2d6075c3fe4583802a160a418c18f030e0592417c6910d0e186a410c821058a0b0c4c44829858a23da410ca79059225d240fc8f50592247a143c47d08460a1a40ec1ab0e650bfe2ba82fe903709cc14048198cbe11f21e1c589078519e61eb906c8b1f0494091819a878745ac27a84b70b1e0f0c1f343e38afa066a1f0c64b0ca2360a0bac7990f2a1e043c283e107c619e40ba842086a718141a9481785aa09c42958020902b106c74a4813934e2734482807113dd204681a8288901f23f447d8299120910ce2dd84328ce73fb4339480d8c0a10ba3f1c02d0df61b9487241c98e2607223ebd0510391006600c829709aa1402258c4b120f1046e08d83f68f470d340104777846e141c91446e399da34ec1148c6e86a714641a9442d885a0f72240c07702a600b437142ef8c0a10d20dcc69703722df45b48b7317060bbc5b6441981da054c01687e30de60412177c4a90a0e0bbc20c859b0f4612043b387770fad08c66718c6104623492405c1471013050c01048078aba4472400c1871f0504fe360813e8187032c06183948ff742048c247f985b2045c0d58733024e01ac2be47f3869e1904912838c830309ac0c047f1842a051c7c98260832711340c947bd805a054c745474f9e0a0d241d9471f8bce) (ReplayFast.packedGroup 6 0x1f0a61fc0431b39302619483271811204602182848cc7010c408433f8cca198a036c077067d017e036805e80b301640fe409986ca306202fc09900bd2a264d88a88986330c4224844712910f76330865d07b9294653c8a5105322a924dcc5cd0a9626e252bc3d714ad30d60e0805d004130c64f8844d128527964f2910f099921be8b5886e984f0d247ab8414938b0a644e249b9a2d610744dc4c058d3a0ff2250ce2b094238942548e22894312842518e2697ff328c1958bf886bf12a41af4be9a1ce30625e9cfd518312e965d290a684cb2ffc1968d0a83cb3f541328a7f03c9146634886870a312f1e7ea81f891cb239416282c313311826277860881f7065407d86f0977f1aac23b40e581ca33ac2538d8e97773b9467b4227844e2d725dcc1df1fc92dce22b89b881a701ec0694a89938e441c4ec49f788c211942338a8884c31a6413041eb876207aa46fc68911bd25e60de84e50c09235e5b9845e91ab096442648d1a17e0a22331c53b0cc627da2b8c1c30ae121560e088d6908745ac4bc426fa2d609ba419c57311a913ce24984f28937070c42a4275893609d22b8c57122e9205e0e288168dbf20cc421428f838a0a3a2cfc4b90b3d06b60d686de912710444494441a0ee2344220470b8aae156438547ab8f5611ea119c23319d525ae15b896a8faf00bc3eb42339ae608cc6364005a3a617fc0024bab9272250c4a283a911e12e9628991591f1d2e863f281bc97270fac4284b8783be0d2234ec6890d392e060d3913290df21bc1594b7b92ca261c14c89748a17045442c850a819309ec06481ea8fab34fc3ea8da2883331ac64b8d771afa10646bc49979b5632841e38dbc9097334c72583c71c75082e0f0820a909321246f4476194ce265c3b0884a96ef33d45b28d8c96e716ec428404b810e012a0c6c0b903192dc66d091e118492bc65788c6c95bf09e482f446f863a309a13cc74d15bd03368ef80cd01a20c5212ec46f04f209725b1d1b31b712b7e56f8c01090643fa2f5c5eb1fd92d1632d865f0a852ade0c7838c84bb0ce412e485f834611da42dc85f10b611242268ab696830d6433848d78cb6197c2e488d695cf3b6c6f54adf8e9a300423791d504b92aae156868e92ef0ce413048ef89de47b2378c0cb0de1237e34584e4803f1a2400f44039006103c2018aaa91ab0c4446a48d7876218ba335c41d0cd5222e08b83f90d12222a156d081230a0ab2220c99508822632071c35901c5222e34886990fe91a7634886990d3a1fd20ccc80303311fee3fd904a90e33414644815318b90abe13581b50d220aba00bc01703f51b3e3678e371c120c9471248539306024c49147e58a360aac3f285a8802f13fc00b48518c0a10da3fec503074119d635e86748fdf267c79e89c48f471df43f64017802e07ea3bcc8df0ef229f416489768ef30b1416189948beb069c3bc45a794e6293414c8a9c86a71ac477e86b10c0509a608b85a68137026c37f401784aa005c8a98ee0820f27244f782991365005e2c8902704d223bc2ca81f509ea41242c68ae7097a3bb409584e722d6041c5a08017083a1ff44288b210caa25b477a84390b6617548d889bb033a1fba00bc591204e214c400826911de04ac824859503ea12f42c68ae7020e2d048b584f507ce07547768353108617d43f68119002e1e8c44545f5a04e235c141904b1ce226221a9cadf06a60d2420a43538a3606f443883eb1ce226c2083c38f09ea16442c6859522d617d4083835291df16542c8826903ea12f4824858d15ce45ac27a83e7025622d428d8b450beb06f41f785f51e0a09ac4774b4594f62d04803823918de0c7c5f74269872616441ad8b0b06d241242c6859503ea12f441c84f510a22b9c13485610d221fb413d88d705052d0660a8b3d9ae60c7c6ba4b21883a19a2429c59109ea214a1a9c3131ce60fbc00983530379214e09583ff204e32544298c691abe22dc0a88939003a250a429c8532351012e025819b010600823fec8430ffa48dc5904b2985f224d2590c5130cd12c7e35e8850962f21643f649b19362277414c89c6813702a404d8b1388363b82353c0830d4d2c3e23c8e9b00b52c2e0079100960702ac04e841a85ef0f5432582f690a345ac4284b01820e3a72548c3eb085517962f28a9095ff1ab491c46478556191a4d0ce851342037a1a9c60506a6450257ccd831b02192c6be4af3983e366c18f8d8c95e331e41958bee95df0cac69c408180f60202477c34911de0c641c58383002604747c4888a85ef0bdc3e04ae7884611f414142f79d260bda56fc47d24592b6e1c7829692e3256450482b9142d09a68b582d504d21a442b08423055d212e4b8884a8c8f146c323429798020a5a567c32d18692af626b838c94d3070c534488189ae220255ac46b07cd0a5e1a4831321ae137c14b4a7f8aee29fa548c5e70631214e1c980bf10a529fe06882648beb06f426d85f494f736446b9823918d929a62de877e8b87308c5fe823717dd16f628b851b05d511ee2e1847b0b79178e2f285e294c7179c83e48098a4e16022f1c5e30f0d085615782b1042a202252dc98314e60ae452e4a5994f62ad2468c0c5088e2342425c84b14b20b04540498f94f2112c4ba45ff892a17fa4c4c98f131229e41608a5294af0f046f3498f93120b1c15c8a6290ef271c3ee89d89043))))) (q (q (q (ReplayFast.packedGroup 6 0x202c76845738ab61eea21dcf5d10b105d62008399087605d478a456f8b3642ba27cd16b0b9a13e22b3c2f91081159608f8e608aab1314020453f9d1a1eac3a8412182422b7a299c4d709cb12e483544c182a20092245ce81000511b60a9824a811302242c743c38786314c61d8327189d0f0e1e18329065639321e1ce25065a38721cec62905823c021bdc4b90c2e0b2c916433980ee437c7dc8fa4865f19a4444430d84b2091a17cd16b0d7613dc27e8b2085e7091c5aa85bc85c31a2419742cf83222602165c6610cba11f455a40d7834a035a151c1e50ce1097e779830084bb20bc333424b805e416c632400180021f6210bc6c51e49085617980c100490776171854b06ce017c25f84b70c3e0774260821507962a74493898714ee48145524215897e12dc2fd41dd80be12fc25b861f06ce077426085fb079627720eececf0a96150426084bf096e122c241852106ce0d6430f812b0bf60f2c4938aa514ee2a840d282c5199e092c2aa855d150e28b433880d10b061fe482b40738d7a12e432d85330b12206455a4049898645ac039825f0d161a4c24b80490b9203ba0c0cd6b192a31a46b08d4f0e3635c2039c0730076130c4008eed228e210a039c4c322d601cc24b80490b9209cc14140738c5a130c12e8c5709860974289862d02863b643f88263032a061c00a916b042a1b7c1e1869109ca211c06640498ada4542012c93d1286102c02f88f1034e11844138823025a25140c089490d562efc3cc87950f361e843c0811f0e8e085c49a81dd126602e481389390e920b8486682070532251c36084ff127a009449f85e708261882012c025059e043c1738f7900121b641ce804900e50776096894503ba0b6410b893500be23c40d3818112922efc3cb87ad0d5604b44a2830d003a0a644a385ad0a42178c3608949061a06f461986250b6615bc3294217842e24e402f88f1034e06044a48bbf0f421d1c3ca8eb5025a251408c89330172081c49b82af070207fc0ec82528233077c1bd81191a9a01ac19c4217825a409c4a241dda04e24e20c0c12d128a409c49c801d07361e6c08f87990fa61af402f88f1034e0c3441280e9128e0a6449a82d713ae0604499874900c207742cb887903f5077635e84e709ea13ec32a896f164217542d98352830303a44a3902712720604273829904de24d20c0d02712721af4186882505f224d40ef90fb06f617b42f8896f0b2e13ec08c8d4d00d61e4a096c181025a251c02f88f1034e448c3cd87b90f2a15ec412821712722eac5ff8299126a077408a82a3077647b42c089330b66148487e8f5d0d1217c459042a3926e24e414c893505963ad435a846100be23c427385f904de24cc2ae8ec305461e9210bcf950303085c49a894900be23c40d391230f421d1c3ca8eb50d6a1184236893f0be60d2429f81d9030243ec33f87cb126511b610b8935025a251c02f88f1034e448c3cd87b9100e3fc44998bb912750cc63a5830083bb017c4788827104607741c081df126506060c0885d126e32248164217825a251c02f88f1034e448c4a487990fa624f42dc817d05c624e2096c05f11e2069c89187a10e8e1e543c2876f0f321e043af8827104620942368935217624e42b28949040e24dc0ee89330ace24fc08b85e708260b949338305055a430410b893b18ba1dfc30f84e70c560cc48a380610259159e49e8c311292017c47882e700120e5c4a08f7d06663d0c647893a8acb017c47881a722461e843a387950f0a11b449a893d0f321e0435d85cd0e3e24fc00489410c722dca236c5e908da42ec29f446d9e2e0c34236863b0c7224f449b8941230a10ec3ed9267127d14fe49c805f11e2252410381b5126d04162ce80eb02090c3618689470a7e10444a1453f928614fc4a2856d126615ac49d839311e20c344a385550d321ac480b8f870f321e543e98eb50ede1f2c79e902703b20c9449c87ed165114fe18689470aaa1a6488e87c50f3a1dcc02f88f1194642c4860893f060a3fb41ff813912850c364a18825061a10e42b289450ade15a42b386930d1617148f7853f0b1221122b2c05f11e2069c34585550d3220942b9893d0816397427386210c36104c2b2893f1fe224ea2b9c30d0adf30c449e430d80be23c434585550d3220941868945211a139c686861b082624fc7f8893b0ae615bc3bf430d861a1ae485d8938861b017c478856b127602ec2b68933034e155434c830d21b624fc182913a994724ec2b589450aaa250c648c1a71c59323e19983431282189c7e34c898aba24ca391c7231f2d320e8cc83ba8d4712e435147d782a61f5a639cd9316ca33ea5e3d03b178d100e73380da84c33a1c1fc826120bd0666201819898e307bc0f9801698cb00bc0e6468d8386106c110821f06721a32630c6170b3d23ee4cd89ad00e223ea62ec31107f530d61948c3498830d8c60c40fb831e03ea61ac31b1881012e61a83f1009530f673d8d909503364c612832b1b8116c634485b0917b22f46c8497b8cfe30f2437d1d3214e21ba472c8e515020b244bd4c57803609c48554bff9286467c49c48e191c22732430d1451395193e1bc91d305dd0fb61f6886087c3193c1f08dc28c8f36ec3268dbc8847108c32381bc939f2ffc64c48e791ce273a284c5091a791c5e1d687168cd31a2c34986689897044409447c3881e) (q (ReplayFast.packedGroup 6 0x3340cc83690bba21246f88cbb02aa073a14ec23d1886234210ec0ab047a234425c8b23015a0584243827f00be01fc0e1841b09a20a7410e82d7004203c4068805485af00542c18051119609ea14ec16105ad0a3e05780aa80ab01540fb40ab851e017c0558839053a23421bfc4411c92031454c844b15250a7605584b900be01fc7fa883903f902ae1478b23217a01fc055868d08b609c42e984c704fd0a3e0b0807f0386173c14781ab160605b42b8812913260882147c0a500be01fc41c8ff5025618543078161051e145c462428f82c2173c2e3807f0386087c24b8ba104fd088e0ca9182843b0584353822283d3030445a8024831705840c540a5a17617a478b80a503d209f461941e9814a0dfc7ab82890b9e029436085e9036a275c8b58617051e12340f4821d0bae0dac1b38214851f3c5c0528f570512185c360916b13ae173c244828f0bad0a4e4568552823b35e464b8d73020233a2052cf57014a04740f88617025504760b0916b1eae079c052877f1e2e09f42e785cd0bd204748f8826d036a04540fe806b052604b414e853124f63f3c31190710c2a085428a88d68a63017c7ab85e9023a3c5c052827d22d6079c3bf81fd206a01ac1498115025a0a742e785cd036a099c0c18125072a3d6c85387d1004a14c43d28d7b081623a214ec1611e2e09b408a916b0c0e14ac03f812506d61d22096c161035614ac15040a59e2e17a40da89d7022a0a2c2fb80a50b8a187c1ff841307660a74096801122f60a22096c779115a1bb4298812c853b357c6c18d7f1af20a7425186db0f9e15bc64b45c59eae07bc144457983da01222a9c0250a63238c47344c98c7620da24ac27f09a609c432a43e39c5a13bc4bd400d801a006c105430b8f2e1c043ca873506161b221c0c5c90ba20f9a1b7c16103560f8a1b6c23f00910d7e2e691f48417082c316435d8896201219cc5470efa05842a386bd0af2165a185cf671f21089e0e9822683cb1f4406081e485f303ac2fd42d982c20fa418542d78552013c40b42d598da05446b942d380be0e52167c0a70a610ade0738094854306ac2d5428d8c9a0d7a125c161096e184c30684f70a1e171444642439fca0e52052d16b0d76029417c8a550c55089e8b585e907024a7c8b381e70b9e171c43141db80d2049a0dcc04304fd065e25a8658832301a4035880a831312b42538dbe81bb02e406e416582a6000a0b0cb5b02ca2de40b08197031240cc093416582c2065c0c48165206a049a0b2c16516b22bec8268b6d0d2e133c0b08b83094617f42b783c70f9a1bec5ae905315ae0db41ae836f0371059613381612092204481a81618d2e0b540c4819105ae0b4c5af822716b605841218ad716aa2d640ed828d15f62d444948b8316ba0a8452281d3135622a416182c512c22924332816482c3092c0478b5b0d2e0b540c4819105ae0b4c167822505b209f45ac816116ba23c41468963056e258216cc08f16b6089c27382d5031206441698b830aa617f40b08666859f092c0e9808f0312064449b424b96be2c9457d810116da413413f41db811e076a113c22716be1a5c16a82d705b22de45ae8b5120c62da41258f8f0992087410d8b7d15ae125400d827b16b20b3c1468b5a859f08e416a82d705a626ac4d682b905760ce2125d049044a092c05782ce8497017c12588f115ae20e45aa424b85b20b548318b6916be07cc5aa8b250966092a113c227112a2de2113c1ff031206445aa8227011e05841228934926f058449ac02511e323c457d493380d201ac010492987b61ffa493c0eb01f9247632e866107611886235862091f30fa483848f791ee32c462c815719b51ebe0a98c50812f08e428380770f5e3ee404b48f791ee05540a88c8491ef32040a98dfe8f6b017c41c475f8fc61ed2184c75f06120f641e08e3e8e5b0684599435f8e5a11fc1af48f182a22d72396c4a90b823c8439648ed80be14b2354d0c30a4e1aa476048d58aba095a43cc9b91f4d098e053826290bb0f9c20e850f0cd921663e48e90904717342b342938526208a2c4d16b0b111f962558e968a17080428542a381a20a8a343c6870fc9211e2c88b1e8bdf17bc62e4143828623da02ac05511a9210e8b581d90d2e1af447648278352017c5c040c980260322412ca9111051f9634987e4904717a4269439d88963e2c1ce8a6b0f2e14840ff87012562092240cc1d31bc10cd60478334900f47440fe47f989b209523edc3f907ee137c18b47d9a4f239a23ddc0251862277c22589d882c706ac0b147ab82d220823d2c9c913e21c8c4de4773a06203723afc30910951d267658d0d0a3d1c6e02f88f88dc70d5c33846df91a62eec18e86e28db307dc1d891868d8b318c691421582d20852345cd8d081233d233fc04318e119ae747828f069107960b4802480af3f5453f805703c9186627f861909ee19ac0504647a2922af428043e195f20f8432346699af635cc1938d7e8ccf3bd45ae4655a0ca088a329ccf518ee08dc6dd461b87ce18460f38b168bf70f5c01a8b2e80e712fc0398b44814312dc8e980a10a0117e673284b90b4612221e4c3c907ae0f446d843c9993e0f2465040a9835645ac7918df90152106a2f6c9231f9a24722f1d16b160516b603b90448143186430880a08b3b0e3c536459b945e2a7c5518e2912510ed62dd83b48b13) (ReplayFast.packedGroup 6 0xcfc0db816506ae2c420b2c03109520c043a8878f24221d5438a874b0d960cfc5e681d102c906de5c2850d06be025c01884a906021d443c792110eaa1c543a586cb067e06dc2ee8bcd02cb05942e745dd970a14341af809709520cfc1ab8b6a8b9f2cec5ee832717c607cc1948ac682cb113c1ab8bc116760c7c1768ac703da2d2a04bc35f0a1a2e1404b85cf06aa0d845e692110f221bf40b280970b9e0d5458845cf812e2e7c1af85cf0686175e23384611505173e23184611525025e1af8b850a1a2d841b084671f6a1da43c792111632025c5cc45c588ce3ed4839876c86bf0d7c5b08573970a0f6c57e42ed88ce1194176435f8ae61434021836108ce2cec0e8870d0eae3ed41af4573970a0f541ec850d170a192c2548b6106aa010c2338af5162208dc5ed454d80ee119c23192090b9d143611f8b7e889f0fa41c189f686bf0d545e6423f86c608fc5b0432197660c94560423f847e2e142578321089e0cfa190c36b15b108fe11f8359162108fe1b1835906d62e1423184610ae608fc5cf83db0a1908fe5c2836b047e0d641b185730642128c1af85c50642128c2b9835f0a99173e2318461241515ce231846115c60f6c1b38e8d15d21d443c7845102aa2b72190c5cf0ae62b8c5728aeb096e16441b38e8d15d21d2c3a887570f1e01e41908ad50c92429a2b9c5cf08c611842b98b9f0a1b0d9c7468bcd0a1a1d422e7c3db0b8b0f641b38bae8ae71534257833e8a9b118c2308367241a486c5d7450d82a614321afc3db067f48343b190e0847f0dac5c2833f047e2b645a9836316c20d7c227c3d506ce2dd21afc4af06be0d645b5435fa43a438219fcb85044a2c9c1b3836316ea32b45b0432188c61184227430f87aa0f6c58c40899f6a39b43f24085810a022200fc33f0b9a007c048430b981a343a178c1d3048d0b868b5806b00d20dba15fd16b0716014c1b74285986e0a141938c34850b0a14191832118710a165678e0481d3099c1424011802228ac18589a314520afc508835f01d10afe7ca82be81d3017c48681390f421d1c947901f05c1004615f80e900210afe5148a2f0616268c008805f121a0c3c5158f7f12a605b450382bf2176284215fc05f121a069c51782bf1efe254c293900d144e0bc4008916b0ae64a3c76283ff0c7a14de3158eca861f0c2c4d1801109fe409c50882c5233e0ffc202907d0bce2892185c30f13fa004402f890d22d60c2c51584ff0a6e41f45148413144a1dc41c78a1e861728a400890bb00be2434508916b0b8a04e48cf879b0f720c2c0b68953240a28bc35d88230b9a14842a6853b108a139c2c045c586be28422dec1171d290d7e0088405144a179c08b83ff00be24348dd8a2f240a3a544a9430f8022017c48680a50bd228a485d8a11044e0c2c7a3919f08720ffc8dd8a2f240a04f44a9430b940e004485d8a1105760d7c51742e192a605b450341ad93ae0abc0d681b48423112c1854011861e287c5168a2905c2409c508805f121a1ac420881a708ee1e843a380bb22d600748cf8f87053201844fe801112a6391c15a8f97055e06d44d18a2f0422221c21d42e1945a28a420882e08a8f151c7fd85a986d2211c414430f945a0c3c2088a28861f28b4514838f05c30b8c51584ef00be243435890170f421d1c3cd87b90f321f4c508919f23da160418785b30a4219344fe8a2f05c206d450391fb23ea268a2b9ca2f143e0b1429385728b3f0d2c01083ad0865146e28d81308b1f03c4142458385b626ec161896a893b17442e4849c85d721941754571920223fc3f0890480e745ac039452b89ae19ca1dfc4ad174d0ee64cb852b23ce3272184c3bf06120ee4653455397f61ebc5fa4543881e0c3a298c0250342067c47e43bf8612212c65383bf199914ae4cb83c107b236ba282c5051ff914662d9866e82c3058442e40a182c20282039c16100e5145e0b0861881130584044451582c21a9a165c16105950dee0b0837a8097058402543ed82c20fb2211c161084501660b080588a1f05844bc44e182c22e8226dc161111513460b0882484d30584134449f82c21a1a24bc161110512560b0888089130584534447d82c216f2078c16101e111ae0b0888c88b7058428c444182c21452215c1610fe90a1e0b0828685ff05842c742f382c22072175c16105fd0b5e0b0859e8557058426d412f82c204ba098c16102610aa60b0850e853b0584215428f82c21a6a13bc1610c4509060b085a8843f05842a1421d82c214aa104c16109c1073e0b0847c8387058439941bd82c211aa079c16101e505ae0b0816a83370584175418782c206f208ec1610335046e30b86a28157070c10f81e30efd01560b08c60809f046c027812b015608f430b81fc809f02ac11e827f038601fc01c841b023602ac11e805f030e04a430a860f0c2e013c08e804d00aa0084068849503ed013e0b0820905520aac02782770db1061e08d80ab030e049408e8211055609c40b0803900fe070c010921300a2173c3bf85750c42184c46f411d8b4a00e408d807f03860474010827b00a23d5a08ed035023602ac00a85a5047a090403f808f0b9e09b424e90670caa0bcc0fb411b851e02ac171823d048201fc0e18b2311a209fc24f84c5097208740ce80ad053a018409280690042039c13880f920ce073c763811b0efa0c143b0811c839f))) (q (q (ReplayFast.packedGroup 6 0x14042bd921682cb031409d8173176e05fc3b687650e2a1d641768b4703e207bc5608b2d005246da062c031018a0dac0b9823e818b0a141018173018a2ecc5cf816505da2d1c0f68b2d16120ddc386875702fd03161428203063a12ac5e7920f0eda1d9438a8759018a0bb45a681ed20f22cfa142c285063a0c7c564428582e60c8212fc17304be04ec5db425f863e04ec565423f88a62eda101c35b006105fe018836b06b6097c5db407b80f601f417f417986d200c20b9c3650061055e01883651611031618e82ed02ae031458d4157863e2ae209dc36b0061046e5628b4903e22f7a062c1f115ed02261f4908507160b62018c23f15b2119c2318461027600c4545898d01120bf41c8892d0126046c062836708be19240ab815116222f6c58e415788ce2e6c5ed8b90818b046c2308463006204ec4c68ad908ce2a2c11f8089072224b404989e705f60dcc2a880c516e9046e044803108c6118411f835705f604ec4c68157171d02262318461152600c611f8ad900f216cc33e846702f205cc0bf867708c2080c21c835706ce115c0448f7d0062046c5418a9f055629741c8838f02a2248c54d86570fd21f7c3f386ef0e6a1ee415381ff0e9a0044755832b01bd046e57e8031011208fc56c8151078a2e52018c0890406115c1b3835702762b6411f803108ce1194230898b12fe260c4ca84af071e2644293829d056e0f145e440898406115c1b38357027608fc03c846708ca11841cb8089131625fc4c18995095e0e3c4c8829d07a20a1408d82f2811301e4101845706ce0d5c21c8ad9047e00c42d986830cfa19dc23080890bae2a7c1c78a9b0556054432b87e70f722e440db833f094a15fa155cad9047e00c458881b7163902261018425084e01e42d1845706ce0d5c09d8ad908c202245888b1d0b8a2bd426392370ba6325c85d8a66811301e4101845706ce0d5c11f8ad908ce11841e882ab13ee12bc02f8921072a024c2bd8089179601541f48bcf063a2ef2155c23f07a22b640a882fd0406109403c85a308ae0d9c1ab84390d0619f42308391071e45ac19882ab012624c4354892e855710e418782aa866301e426385d3099a04c45cb430f884e08fc17d8ad900f21c74187870d02361d5c9068bcf06be0cac5de8ac307160bfa155cad9047e00c403c85b30cfa119c0b9817f0cee2cd459c8b43200a046c5ed8b3f0cae0cac3754203847e0bec1018467071e118409d897f02ae2e3c2eb4203827608fc17d8079066208941a08f5906860e441b9916b097e116c327834b085e063c85585a3099a0e34155838307e62c1c23586c3115a080a1c1c2250cfa05e4232846114ca2ab44958aa905463f7c51842ab897e197c29c82ab07cd0d06198813b15b2119c230897f0126017c490433180be04ec1ca8343066200940ab8202866308fc1ca834315b200c41018157056e2c445e683d703a608fc56c8b6506622bd2101c23f05f62b645c88c97171e15345cc415795b205440ab8b18827704ec1b381688277080c1c7814f047e0bec03c846308ca118409d835708b211745538aaf15662a4c14e83d1078a0a1402a82f317ce2f6418e83e917890bce56c823f0062149c15b8bcf17920d7c1a0428595b208fc0188be1050a2f2a14ecad9047e00c45888b1d050b149c15b413b840645ac11f82fb00f243541b9838707060e941a2813b07f61a7425c82e1050904ee231820308c20d0c1c78aaf074a0e0c1c3838521aa01e42d986830d0219dc1ff82f302760a742288ab0853b179c30a829d07f912be11f82fb00f22c745ec83d1075a2f8447c8055178a114e18e8be68407118c230846704062a2a228c4ef21de180a1eac7c70ed90e96231846508c227dc1a18aa686bf0c7411f43319676153459a430f979617145f0423f96c20d545b0836106c62d840b48ad9047e2c445e68bd11722054c11c80250086093a11fcad9047e2f9458c8b99005a054411c82b6847f2b6490687690f1e0c3c58e823f16090c3e56c920d0eda1b9c5b0802d02a6415402187d0856f483473f9054847f118c23081570ca2114a0e8c46308c20f5c01a84ab237905963ad8767241d025e288819a80f3025c03c816503a20d8457441d1812e0594566823f15da01e45c283d90f160d54572416586ca01e65c2816500f2074415b8bae84bf483c5cf41d18ae601e60b2830f03a200ac12f805f047e2e14231846107aa0cc4194831f0eae1dd41d2835b06be3a345e88be50eaa1d4403c87150f1e2d5c228814f107212c45a14331861e07440158b85095e0cc21eac23f170a173c58c430f82ca025c11f8b8515c62edc1ea8bae83a3059404b823f170a07445718bb7175e0c3c1eac78b06b62e7a187c1d102ca2ebc5c282b787b22c220e8c165170a0c3c1ea816503a22c6411f816517ca00d40db850c83a30f5411f8b8515fa00d40e88acb056e2f9c0f9840916850ade01c8b85006a07448b5823f064e0c745f08bc500a6048c092821d056e00822e7c1d116390f565c28165012e2ba41ea825f006a2b32286c35b1799074625781d086bf2e1425783010ea21e3c0db921117aa2f345e0844f17b9097e5c284af012e08fc5768ae903a3097c90841b7a13e483a0b2c09706d22b6204bcb850a1a12a41af809700623c3c180833f0ea21e3c908816517920d5c5ea416586be025c5c2850d0952) (ReplayFast.packedGroup 6 0x3e0109033001d008663884fb09ea002c2c884ff0052045c007806900d604a40d58021071e1f6c07c827e80430e4c8b5802100aa45ac7f685eb0d221a641a6802b0a3e23640b587d080ab0e3c875402b813e084a014c4ff0331003e095800b80aa003c0058c71005246b434540298052003c005802b235a1022015c5910052002c63882470af62ff467c8cfb00560bdc23f86d280f30c7c6894029801616440148d90808309a420a4029801e002c63882470af636346758c17095a00a402081cd0e1e1ecc23c86511ae501060058c7100f233aa007c11109fe105408b82471dc23bb422f916b09ea13ec30285950b1a0d5c5c981868017002c123857b001e0d841b28355008601046038bf30eee3112020c5910ca615ec6d1850707ea33d2007c3610b2236ec005c43909f613d48b5828f09f639542c8916b0872002c2d98b0109ea0d54406816906fd002e02084fb1caa39a4005800f00aa19fc21c84fb09fe164427a916b0af631f467d85950b1a0e3c14384151ce6045c602850307ea0a12020c16109f601020b0c2470b22308c021857b048e05845f785910b8630941ef81c90f6e41cc5fb41c98af6091c5f781530b22170c1ec875f07bd058621c82470b2215ec2aa906f02c219fc01185c303920ad45f58bf117da0f0407684ad039a2c3c1d08e830e1a11fc22283aa856b2fe40a98c1b078203b483a8bfc839310e42a98c4717f62fd460583c10fc60722155c7ed101d0a3e734800f0b2a1634143c4d1092e0a3c17783eb0859058627d8e69001e13fc27a916b20e2413c2d183eb0d7a0582142cca51b5a009c21c83b9194a370c67c84b10e261bec38687751c66491c2228e8a84bf04f4058422387fa0e2c1114247823601560888054848313fc16b423f849e013c12341118b2219fc2a3811082e7185c1cf9251202a0dea0b5c07f1fe904460ab84f90abe1af41c9916b02220da458580bf1f7619bc336838f02d612e431c84151ce60a3c08b8c048223157c8b58173115623ac25c83610596044411f801704fe01a4035819104e2008469382fe847f157c35e8173030e23ac45591eb07de12e48b582cb0fa20d840f885030af6401c569889e8223157c35e8173030e23ac45591eb0be61f4413f824106ae04420b9c1570fa20094060865d0511044635e855f050e044400a800f02ae00947ca83930a620ffc27c84e722d622ac47581bd030e16cc25c906f087217542b084150ae217cc1f583ef04fe03d40b9826704e208fc083896d109d05ce1ff8267087245ac034806b024a03d428a802106d209c43e8824f0a6200940b98571047e041c4b68bad13dd08fe23888930f2a27ac77a8fef1381080e1708ee083a32c0c09441b790620b82003c007205905e60038fdc82e727241a989cc82cb17242e884cc806f00dc44c8cea806f00dc0198c9882af117409e413b8b5a39e208dc1f3051104067d1843281ef017c48040c5856a05dc3cf4079846a35ca018c4b9039e0f9a003c16516de05e4003823f00f212e426b86170a0203dc003916b047e135c03c84b90062119c231846106b60e3c4068a8a800f0314018800702760314003811b1785001e0b98157000e06dc5eb8101163506de08d8156800f055c003825f036d05ce0ab800704be05cc0dbc32b167d05ce0ab800702e60cac5c5417382ae001c0b2807902e623e4155417382ae001c0b280f90ef61c44195873117be2e240b380f70ac62d320abc00700c2097c101817302f22ebc0ab8ba302ce07e20abc1731766097c59684a702ae05fe07683c1207d03de0bc80790b460fa447c844f075e005407b8f41119e0c6208dc32b000f05fc12f8007157605e4563877b0e261d4c5da83d71571001e0bf825f02ca001c59c83d502ca00c41ad8bcb241e0742003c28502fe097c0628007161a0a1412f80c502fe001c598803106ee1c4c3a981b707ae046a0dbc17f0d2a0a12003c03100f645ac01c807902f2014c1ad8021024a0dac0738089000e00d415b8d19166a06dc5a14007806245ac01c8b1915ea2c541de8006856f12941bb870d207e1d5c1eb8bcd241e2f92142c17f04be0594062803117be2f0c5648b3f02f2014c01c84b317c645ac03d8b1b00420f5c90f417f84be01e41429035165a05fc3b68b090e2a0ddc5d94285806201e42aa8ac084bf0a1412f8b6085570cac5ef429d910a2b7a142c03106d600c45bf835b15fa2dac01a81b706d20f5c5ba425f80f200c401f8f8c840705940188365175105960b28203157d0596018835b04be00c457e816507a200d41938bcf036e0dac5f3425f95fa05941e881f308122c9a11fc0c516cd080e194816582e62d8209dc3651739046e1b48bc0800f0314018846708c611941ad8bb50e961d5c3ba83a7000e039c19d802100a62ef2062c1650236031409d831d17bd07461b58be082770c6c0b2411b818a05cc08d8ba902fe1d943ac82ed168e0c8c0f88ac0823700c41ad813b018a046c3ad876706362f849078bca8237139c062831f05da0c6c08d40d580e6196c0cd4097896a12e48fc809707cd03160b28079018a0154324813b0062118c230836903a2097c5f281f1169e2c7417683d701aa1d720e8c03106d2059418f8079018a01543248203095608fc14282ed0eb61d9c9078bcd03a22c42142cb4b03a22bda11fc0790c2e12e40f884d91586)) (q (ReplayFast.packedGroup 6 0x21a42d381a7032e29dc35789b124fa448c71684ef23da1e543cb879b0cf615642ab855b0b661e14380811f0f7229b42c0852124b62dec049877300aa05dc05a804500ca09a420a80bd08ae18e41a1842f07d219c205ec525114a47245388f4b02b6108405e885884d329dc93e80930e5e01520cbc1970b4e06be53b805f192221a20cbc9b114a2149c53b805f10d2156c53680d10b4e3dfc4ba8203022e29bc134879b0f72390a0c7c0b9033e3e5c163874507561bbc7f0417b833e3ca47a38a790422294a0bad16b02460494035806904ee202c42682fe82df26bc4e289d4829b49545c69025197d05061368654802b0fa400a903c80f301e460341298a560bb208ed0350699044631e86410a6d03ce08e80f30769043e26b90688147028c012818f014600944f6812913c6276c200810f1396044415d816d137d043e09489e313b6028c01289ed0802017c48190bb13e6176489687990f2a1e043c2810f08b227a40a0845d13e905061cc8401088e0532087d0bb13e627b44ed812913c606bc94389bf028205bc4f440a3814627d44ed8f950252278c4f68401029e272c08881751ca5028e02f8903033e04a44f189ed1f161e643cd87a10f02047c3a38f971396065c4f980a302f6043c06f89b500c2105475141979f161e843a38f972176272a051c12913c6276c4f680a313d210042ec85b907ca16841cb89bf1efa0d0c88689d2825327b409489db06660094224833507aa272c1ee89f3081a065c69889b522d226fa1eec41323750f567ca8128866b112409485f30bce26d44f981971f2a272a0cbc299032d0cce0ab812993b627d409480250d56017c48181a7081611dc3d087471f2e0b8c4e541298356017c48181a7022e04a477089db07fe018466a83078f36047c06f80b305c1065e854840b13b5063e0ab89f482eb1bb4430802502ea18ec4e5916b224e451c4da829913e6208c2e68197006505d64e586b9031e052c4f4843f24ca1f743cc87950f021e1419a89e313b6102c0ba841f00120c1419989b522d21a64183838d13a50cd689589b5053227cc175c6bb0b9a1c7a11bc4c308d508c632e845e83a306ac8b581d0845702cc19a883a845308c4114822b046e319a159c239098101b620b806c81a71ae448c40bf801600fc1c980bf06ca034c29680b1107e0dac2d4911924860acc1498d7f117601ec1754317933a26a415d899e817f0d9405f80d386d204f205fc00b007e0e4c41f83930ad615b405f80d30ad20c5c5f482ff1b39087e32f821e83b7044c0ed42018402186a18ac1950629056e049819f02b50f363318a5715cd098625b8516848b091410a41c184c20fda025c1c10095032600d80c8878345ac21d43bd87b614fa12ec6bb04b90ee68b587928043008442b4315830a0fb2148c26b0521031e063841306290ebe2fa8f8b02ee1c243cb41ada2d217c40d641bb878e06ea06bc06101ad027604e881480c7422c09c84e700c61e521d5c0b9034a1adc8eb8c830e7a139c031ceb500c607e216ec55d0dd21bbc75a87c511aa16140ec82dc874f397c7aa8a58845332141148d48874b33ac5fe832b19ed0e8600581fc868b0d141c64391852619a2019c6bb0f06061a017c02f0722321a017c033005e31521c8c02d18b50e164e5839311f90e0e35986af13950dde35687eb0fed0d7e0a98c9686a71854330904e85db12e4176434f85de10443bc400f80a6003a1a3c395068e0e321a6c1fd0016185c25c91d0857b0af44dd431387d20edc7ec904b06260d3c919434189ae444a19fc4bd0677135c17642e9923a233a06ac5c90cbe0d8c32d854b0a7245ac26683e7031610ac06a80c7082a367210fc1cf0315077e2ae899e836b1fe4176412182423f52038ca9b149e2a8453a8115124a06943598071151e44ac2f98b870692297c00881d903e202e41744071949e29d4165807121f6077c34486911e0a09ac52f81b5043e47e415d8f5d154506d653a8aa1080e467a038ca4f154229d408a8925034a1acc00880b900e206d43f68a5f03b207c4174cee1130a0ae409991d705d21cf433d817880e324940088aa1080e293c53a82cb022a45ac34486910d320cc410f91f900e200c40eb919f00c23b847ae929f13110cc6246848505d90c8602188dc861f0ecc1a4904a85fb010c1b1836503cb093c1b1836106ca079217bc24f03c90bce7768430802b005476b42bd8b060af2177c8e5123d0bb6005850085d735ec1938d7285b3104c76b42cd858e0b3209dc13b206a35c209dc5b306ca0d8c45b835506ca0d8c6b88c95027631fc6ed802d06c2377c0a990550dca1c4c3c480431a0504ee1b08d7109520d9464a8c691ad6359401681530c9604ea16bc4d7056d0b2e8b58483091a184214acfd905290ade00584e4856b0d240f3866a851f370c2fe8dbe850f19743308186850b21b47654269880e04e20c1c18310cd09962a5853905d5091e0bb80de84831b8c1ca421387ba10a20e6c31d0c7e35d20e4c31f193505868b88724822327b48cf89ca80ab100c896404d86d61a148b5836b09e61b0445f859680570f2464c83cd1b1500866048264801f01341c6400b89f6002c010800e8053039c499400f8cfe003c27d800b0b2213fc8b5857b006e36d46798c9f1b1600a48df83c5079236a412085f9059622843fe4029881233ca010c3030255) (ReplayFast.packedGroup 6 0x6bc4c2805f124a01c406e80a280c701c403181af130a028c02f892501ba2a6a031caa1035e261402f892500e2028c049916b15463e5453a82c30d66475c3a2879d0dde2a6c0318fc3152a2a1431c80b908723d7c1a5814512663bb205cca9b00be24940d78985033e11d2038c0b9035e261402f8925038a01c41088a8f05d62a8c16386ad04561d148eb422b85d62a8c3ce81af130a3e2c54d421180be249454d86b904221d143ce821d880a405a108c1c500e206bc4c2805f124a45ac8eb8f9705722a8c52f88230b9a007c0e9853b103618aa0edc4fd24f107160e28a8f1536101400e41c5838a0bac54d8aa3035e0d744c241c5835e261455086b3038a1d143ce81db1535018e0318a9a83b7104442f40638f3a06bc0318984838b06bc3968984837f099c14141799f2a2a8a038c05f00e1035e7fa8eec81730b8c53a401f803e2102038c1af130a0b6c5508071149e1acc1378115124a004406b8aa301723c141488267037d02e65518f970e7a3ad405c81d904a607fc55182af14be1c8c1338f6481af074c05c89d7059606948b581ad0c5e297c15c813323ae1d1439e87030dde3ad439a80d7150a07140ec825304ae07fc33d824d02f2023c7dd84391f3d071616587ed06923c143a781f90782099c82b87f31d422a5206bc0b90f523cbc0ff81d9049a07e404780d6837f1c8c52f41af827a0da403c417b85262aac41041498d9a13c2096c4bb067503ce31b86350c5620ba03cc1ab03b61bfc03585aa806300c430982ec80570dfc5bb4021899a038a00ac3c900563632009c0350dfa03f4073800307b6249c38a82fb0ef6005401080790026357473883db07660fa40798d29063a345a079c5af062a07140f6830f03420ab2009c0790042005401a86fd01fa039c00183c502f6249c079827d1aaa470c13e923500263544699812d02ae074c012822f1ab219946ad412d8b46131c16c904e802741c41f584c7007607b42d183b911f2470c0df81d320c6459410d88b10a1e004c1a9843481e71c543bd80f30dfa000c1e28cf081e701e400a87150ef600d437e80fd01ce249c47c80f319fe0c7467e40f380f21bf401a80fd01ce008400a81c520e20fac8e185a303ee014409685d10c72210c18a805f024a24cc03580f301960e52096c1f700a207142d1831511f241c41728125126601ac0a4812d24d208743e880248343049428a893280f31c543bd86fd00060f4401a892705f601e46794021802a1c543bd80350dfa000c1e883db124e0bec0d783c305f60084108832b0341084613e8dca835f005438a877b006a1bf407e80e700060f1449382fb035e084430588f918060cac68d42118dfa000c01a892701fa00540d780e7078a09f410888f9045611bc617422b863e0cac6e3421198520cac6e441af878a0f6c6ae81af19be0cac62441af85f60ecc1f486ce802b1bf40bd800307a21c543bd801503e633cc8b5800b07b633ec0b98cf4802b00d437e892702f6000c1ed83c50e2a1dec005812b002a07bc0d7831f22be0f6c17d82111aba368425e834109ae00641898e7084230b5c0b9827d1b8906be8af8c2502e609f461641a184fa30aa03cc5df237d005617d80791aba34742d78015061501e616b82b7073e1234247849306f601e20bdc3d7000501ce039800b22d605ec27b88ce82f741a42e3809680e7002c039855102e345ac125415b86b60e3206ec44b075d018e0d0843f176101162d3805f10d2018c4d8815b00c201a403580dd008a1ae456882a116f5011602f886902b6018403189b1008a293c53b927d0d623e1c2ce40dd80be21a40ad806100c626c40228a4f011e02fc06e8a7724fa01520adc0631362011452783a100c626c40228a4f00be21a405f815b01261bfc5bd415b80c626c40228a4f017e002c37f8b7b02b629442a2882882b702fc1648c6a80c7017c434916b03a6056c04d806316f60374902808f247629420adc1d300be45ac0ad817102f60a2424e80d1072905ee02f916b02b605c4527886900c2069c00880b90aba037c319811f14ee1e6c1344171801613a419c415b80be21a4035806122d6034c0bd81af0ada003420d815b040604f421c822a82b706bc0bd8a5116f63e2c2a481d300be21a40d381710422294c0ad8a60835f05ec00581d3230e233c8fa41978a92093a0bdca4f14a2017c434806b00d245ac0bd920516f604de0d5857d026d05ee02f886903a629dc52585db09de224c2d9828880c7074c53b805f10d245ac04d819716f6293c0d78a511f16112c3cd87b900c609540fe81e320d205c44c4817a80c7004405c855d00c618043b541af80be21a40cb8a4f03a606bc00880b924fa018a0d7c1d3100209da06ec05f10d245ac0d789b104da026c0cb8b7b01ba48144008a5104ef1274144426d80be21a4030840304d3017c434806b00d21ae40d3916b073611d41ff8803082210e405e885b152e18e42cf41af8d72017c43481af00c22b4406d8b7b023e06ac3cd839b07fe47a440141af808a0e8452741978016393a06ec05f10d2004405c8a4f008a1ad406e89b103a60b720adc299148d02f68b581ab1bf21242022c05f10d2089402285a7017a2dec0ad83ff0b7a06620adc05f10d2089402285a7017a2dec8cf82c5027a117452840bd8d6e0b0c5688739233d01162d38045002215740d7404580be)))) (q (q (q (ReplayFast.packedGroup 6 0x36c1e6405582ea002c00b87a3036a005c02a803b0fa101560da80170fa206d403c90270016033c0a49027001606bc112801707261a14197834f103e01543bc4149a2d6005c0349119105205e445640cf819e198c005916b002e05242638069118244643be8d731afe0734143904f01b5052633181b502ea002c0d780170af612846b98d7f1a5625cc1e78d83099e0c042fe8148819f198c81381b5001606bc1128061037a06e40df8017072603041f086851332033c4be41bf992e09f46b98d7f1afa354406084a505f106f600b86748373409c005916b002e22b40dc8069223205e20dcd027044a1de41c9881f115a06d400581af002e0a0c138827303720d3c02a41b98c3e0b6434787aa80ab089403082ef00aa08e414741b5844a02fc0ba800b03ed05d6112839322d606d401c81b90a5a178c04e82e1071e09640ba41b983da005c6a141b583da005c3e841b1a4e60e3c937907c835f089400b88c3017e22da0cdd16b002e23020ccc9c912020b444e8419387fe41f4339418f8c52064a0bcc80b246d056619881ef097a2c5a0a3c00b1e4902ee8b5819101763b6202cc8271e75005e1c780168083461c4478414802f01041b180170b223672020c0590a92051c0ac836306d60e4c2c881f706ce0d6400b85350082078c0ba88d301cb226c45190a51b0e03942368cea82b316440fb839306d60d8c00b85350082078c0ba86df02b104be0bd90a48083164c2c58591002e45ac2a08787025e2114020415986ce0dac1b1817902b105ee44d8679113905e62c880170a8a05a40128c3102f22d9418e8c5f02a6322a0bcc02518622d9436241598b22005c852414786ce0d8c2c88017214a0e4c2a480590af205d41b3836b06c6164400b8169113605640a388a302a600944538d7e82b305640128153114505664578d72828f005c2c8836311360f5c25288a302a64384089c0130ea901661b1805881b3054c1ec848b0961031e32d83b0811b0b9c4f0405981b2005e2a4838f1802016400b4065801607ea02cc38f052e30042a2808d072643d402991cb21d6421424183e90606016405f857902ea031c81388cf00f20d9c0bd806480b30e3c87a8058802f0d8c00b408d95b64a0481385490b2245ac0fb81fb098602fc936887f0226298c0468513191a1a74234859306c60d9c27080c1028635ec64f8db11aae36cc6c582ef09da0be20a1c34f0cd1023629a81130b2207ec936854903ee02fc1c984c322d61a7426d8593030e08241f38311098645ac1f384db21220d640a18933028e029c046414382861c5a089c591022607ea090cfd509c6048456f829507f1049e022815882270e3c84240cf9f960a644b389b715a2246a02ccc0103ed003e0dc800f00b204ac819861e80b340d4095400f819e03c41b0805f22d6104c021836507660d8c1ca835506ea003c00d860f0c2a13142d290351dda39ac94384cd05e609ec0488423053e0dfc11487d4801f033c02f8395001e0d542098043024e3bb47358113092a19c402c411380be0e540898659178e0e32007c35508260c0c819865909060e340078318819f017c0ca8043072a030c06880cf024e00f418190330932120c8c3417783a6127442a830c82e702bc03c4159833210546b44145a332160207ac6b707062732073c0e711f1037e00d812a81bb0f6c14640db88be0d5c07a40d791c20f8c4e491a70c122382062cca11a5e36f43ff8d58817709c431d820f126501c635d8070817318e491e40b79cba467c0ef4093866218dc0cd40659afa357c17a804480af02ec3b9401b856e135400d800b0a6640da00dc4b90c2e006c2d181d3062a01cc8b582f1036a09fc019c0f90341006e2d186170972413c005853300e6017c8b58331229205cc0198057230a470c36b801b02d208840f44057872a0d0c55b8f5e8067002c02f916b02e6185c25c904f06b600cc8e1863906960e8c06b83788067055c585401fa06604aa003c00702ae00ca003d0bb14e6248c00f8a5d153e081c39e87350e8a1bbc31488b30066018c35b81a50356019493d8a4d151a3dcc2f08a83000e15740088093054e07fc151805704820d6c0b44093840e1d1437781a502ee2b8406f808f00c21bfa032cf17022a099c770901d00c2091a019d0bb14e6018c00f8a5d1246260c38c873f0f5a1cf439a87450dde1c0c0998a5b034a231c4648033153e18a47c88f9d04ce024c0ac80eb050616cc0d88aff0a460192049c983003e297485d8a7300c61c640198a9f0e7e1eb452d809306be0f4a049c85313b2023c4c1801f14ba42ec53980630e321cf439a8033153e3e847c840658d6e40ac7b880db016a02dc10280650da900ce85d8a7300c6007c52e892313061c6439e87350266296c35b916b0b9a024c4ec88530f3e497c21c8a83017247bc2908033047615dc00840b980c618943938ffd1fd60042049c5cd0266154441b8625037e0a9200fc063217629cc491916b0172004404989d903a605b44c1818f153e1aec2e6863b1046007c40d81bd0c5d024e1128092817302e4049c923217629cc4ec80630d6e05b44c182c3018a3dcc21c8a831eb20dfc049887881733cc41ca409389ee236a038c8910c3a0cdc0198ef680c701c40518a9b017229d435c81af130a0b0c02f892523ae1d143ce80931546018c175821d151d02e60bc80939536) (ReplayFast.packedGroup 6 0x1c68b5807081e745ac0794111a2d604420ffd16b070107b68b589e483d3017c1a341dfa2d60a120b5c05f02d507368b5826481c7017c0714097a2d6025a0b2d16b02c907168b5836e838345ac58941bfa2d612420dec05f048506468b581908373017c2cd41b5a2d609820d8d16b138506be8b5888e833745ac21a4181a2d6136a0bcd16b0d39058e8b588508293017c4074127a2d6203208bd16b1029044e8b5877e821745ac3d34101a2d618c207fd16b0c5503f68b585ba81f745ac2ba40f9a2d614a2078d16b09a503ae8b584cc8197017c7fa40c9a2d61072060c05f121102c602f88fe813b017c47e409180be243a042c05f11e501f602f890680b3017c48b405380be242a01dc05f122100d602f89148067017c489402980be00cc014835700a601641ca803500d201f401d841500f60a8422f407b824645ac2dd82ff07161bc41d68e51086d01660e9805f00660e5402c807d082600d401481f3007645ac13e861523d6279403c818704260df407d82fe80b3017c019807d00520d5c0f682430826014c01a804308720b8c03c845f24660a4c1e7805880a701f401481f306ce014c20980910d2247ac41a405980be01840088063000e1b442f6405380fa074c0f6805f006600a41ca8fe500b2309c1b382e3006a055c1ff88b500a50166091812522d6068428a821b032220f2029c05f014614c406b804980be018440781b5020d00d61b48028806701f40f98032805307cc03e80290067074c0194029805207cc6dc807d00920494021805900a600d48bf8089214900d665086950eaa328406080128053012403e804300b207cc8b5807b013a0f5c0608373006a0214014409d80b201ec6528c55007601a48b581630182325c11c80b080f700ec03e8125024601a402c916b02c607b4060809d00f6325c62a8c93045a02c60e9802480f707b403e81250246027402c80c1009207cc1ac807a813b14541b6872080f70f5c04e807b18f102761eb807b1afe3694453848080f7044c34a4049807601a4021805922d6058c0298d8d19320124075827d1aa5012664c8c6d02a601f44b98123024a07b46b980fd0dee1b848568d390a2a074c1598d9100921c8202cc07d007604f40e98092806b00d407f86f90ea21a543e08dbe80a701f402f805300f600ec0e9825e80a7010c8d681ed00fa07cc171803b00be45ac034816300a6018c29083ff0486309c008855d00b2011464a8d6b18d2054c4c38ea912c90166031852100b2001a029d1ad024a017c8b58373010a24cc1ca8c27070e0d0c0788181008a014c12e837e8127017c03d80b080fb07cc03e81d305c600ec8b5806903ae024c61f804d013a032492c80cb1dea1bb42778db3081e0af2065c05f22d600ec0e981ed00fa01a40eb809303060b8c61f804d013a032492c80a721a2042c76c8589228e09f4138851d126608641f3839510660de41db80431e5a049a064c2e303060a4c43780c5069e3b2c0bc861e818b36d464f82b318e9027617181d300d201f401d809300be20e41b28369002a20842c482bc812701a48b5809d054101f6331866880a703146dc404b809a3672020c289033245ac02091b5009607dc26b80930061012e600819900960fa40c180411ebe461413f404b833201047dd81171d8e006c0fb84e3044606640208fbb1d8e006c0fb804b04fd010607c814903ee3004271819901f2499c035805322d63e34468827f090e032402580cb01a20102025c12500d645ac07882ff1266012c03e9269042903269338b2309c6045c8b580a71d0e04040e080c9009e3caa0ccd22f1faa07da07cd16b206a013413f80f905a624cc93483e9027a0b8c8c2835106e6161c9098293002a350c474418d80a645ac0f990f509ae48bc08d84b905da07c42f28613069205242d183e7099a11f422082a90a3e190c825827e829348bc26b926705d9026e8b5809a828f17f432583bc823f0da408f4137802e051a08fc00b0379036e00b877c81a745f4271877e819f240408389c9134a06344f7408780fa021c124404d95b60e3c0268c01001606c49368305204e015400e80170726018406785310b2e07dc352803304c606641c9857b01a626841c287371209034e374811f0ede1d0c75287ee809b0e3c00581b100aa409c60080cf020e0e4c87584df05560074298926d002e018444481f701a600cc13187bb08ea1e6c08f89a0803b0154026813701b63eb400e81ab0292066c0834149809a3eb406d8055003a27bc4e486b3072601841c78198803b036c1c98055009a05242bd8fad070a04dc0d5801d101e066e6138fce803b015402680db11b200720a4c055009a04dc06d8fad11b205240d7839300c2066c16781b5834e204c47d912d05321e6c2b2899e835f01340d58137069210547e74149809a036c02a88d91f5a35a409181488337002c01981f68293069c03088e1060e44b2026c00b00d201ac02682a0826f01e401c805122d604da06dc017019e07b41448157047d033e005917c8067033c06d80431ce207b400b877d0fda033c091916b050600cc3fd40db81b607b400b877d0fda409c0cd80550872011443b40db83da005c3be87ed204e4464067819b017e0ffc02a81691d3a208454440cf833602fc1ff81ed007601548b5801704fa131c8138f0500d201e488c882902f20a4c8278c971512)) (q (ReplayFast.packedGroup 6 0x3a3460b400b8016003a003c00b000d048600588068147002c051411f80160e9a038c00b00e1046e00591d08233002c0de410f801606e2082c00b0c8d040e00590148033002c00c40fb80161372079c00b1cc9039e00586c681c7002c50c40db801628fa019c00b006503660058a0a81ab002c51c40c98016256a063c00b140102fe0058874812f002c439408980162902016c02d00db071c144402d8112010c6738cfb0bfa128c1b2836118b633d404b8cf106c6012c325835519de321c786802d07b2041423d8ce50f9246143ab806c812f0224021836119ea0d9462d8ce719f617f42518cfb190e15bc78e87bc8113010c67b40778192147c4b4406580160b4a02ac3651175013611c8bee809700c46118ca5009636d4194832d064636446df8d9f06aa0d941b084d7025a369c63d8dbb00ee013467c80d90fae370c2448e5a809b012c6da803118460ca40218d908097012c021804b194a00c46118cf9009a36fc0c483251b3e0d941b08c7b1b7605fc06c81531b5a370c073887a809b33e40258ca50036370c72a8c7b01b20d846dd404b8062364445e8dbf003630f4025840919f1012e0058ca5006222f46df801b1b86401c1a084d71b2212f40f78095020600640768d5b062636b2018c02919f2198c6c88ca5006236d41e884088063198c01887550e2a32946c8802919f212cc83c40319b2232947468dc3003636fc195869518460f1418e8dad1b3e0494044401d89ae0cc401840178bc63b82006c23d0511002e006800b003a0e8405780be8017002c10b800d06ca047c0638017074200e4028804d06d20d6c0cd837f2149005e00681d3017d0036006801700160e3c60c8c01042d005e01480550ada003406a800b01b60464035804d0096025c0718976801b015409b86a501aa002c2b6821501b6031c00b82fb023201941c7836106aa085c0878061005205d4079800d020e064c0a48f8702dd003617d806101e600f40f181e1001a0924105820d04b203ec0c18fed04ea25a4262887d0612011207dd035024a163a032c00b2502085a02ac05500ca4a0408d80558242002c063802900d207dc02a86c1014a07aa02ac029002e002c09785cb00d6048481380db018e01340fb8055003a064c093804b114622740128049024a048c632828b03ce3dd444d871104ce05440a98731214a0a6c078826b13ae0d5c8cf85150f4a46e407d412f8052005c0f241278016358a090c029032d046e0058c19021f010c1d040f39ac204ec60940ef8b9a1aec2b380f301dd0406014812a81f7005c2b040938072024a07ac2c1031d03962bd80f481c7048c0d040dd8bc605aa06ac017027d031e00b91188187065411140a18472037204bc27f04e2412c874407b8a36044a038c0c303d1018e0d1819f01ed00be85d89c680572fe40e48c988043384c09c4005804200bc1b180170bfe474c002809701420d9c1e5836b0e0e144c169874d20d20b8c2738169002e1484031800700222084413855d028a263c847400586ce008400b802f005612fc0028029214e0dac1224005804200bc0028017005612fc8a8845b026204aa015c02b004200bc1b58359002e0d9c03880050c3e0ffc417836300f6059c10b407ba35a10bc85d87ab000e467c5388a79087a2d8a015c021005e005c002861f00e2474c938400580e20084017801723a600141c58e1a800b01c4010802f002e01ec17186c7042e005c87c81dd000a00aa03dc021005e0d8c00b91d300e2444c10b816700ba3f54600836706b2031c0148def05c201ac03d837e818f005c03882171faa0fbc010802f03fa1fc411b8adf24c61b1a038c07106ce406a038c07106d60d9c1b190a5183200a40bd823280e30dac010802506ce0d8c85288a302a6226a017c07100e6046c00b802f00e21a84087880101c501c610b8071019e310400b82d3042e01c429c854b1faa138c864817912d2031c0c380d50b62059c14080290086307206ac5390a96085c7ea8179219200840ab836700e2005c16980c7030e1afc271802f1fb20d641b583630d1e106447a82bd22d20112067c0290511031e10b805d1faa13ac11040718a96008400b818b043e1694169857701aa2e9414e402f8d7600bc10b854b0a72073406381b0805f008400b817106ce06d4038402183a600842a7855111a100ae10b821b20bd008601081d300560d8c10b854f0a7a1544112836706b20dac7ff802f16ee033c2718167024e0dfa067c17b01c900be0e98225235a033c09780e48057074c29e85f7044a01cc07f859906ce0dac1b1802f235a377463990390b7e2cac6754021804208942a8812b005203ec819807300d601a419b836706b20dac1e58169033600aa07dc3630042187c09580290a9e14f407d82171b3a066409084e324ce168c24d40218a9e040410b810f002e405410c80170041040610e80170aa20b8c363810104322d040c086932292074c36c4181802e154417186c7043a040405380e2820314f46008fd500ba138c0c0822104120402110c5770d3d08762a7853d0a15086e10b82b51fa9008605380208433005c169421783ee00a40fd4215802e085a109d1471fa625a2088c1110461034e4b480eb0689033e8b580d280bf017c0674159a2d60562108c05f102506868b581a0840b45ac499400780be001a018d16b0061008602f916b0041) (ReplayFast.packedGroup 6 0x15e0108a3c80130024033800302ae05b4019400980ce001404184c90012015c045895e80af019c02b8009800a020c02c800900fe02440a5864503a642041078fd3049e48d47c080ff021209c4102407f80b20024033800f000a020c26481d3044e02144ab8645029648d47c0820f1fa609c410280ff03f2417c172807f12a902160418059044e074c0078067000a13249028a370c8a052c91a8f81041e3f4c138820501fe07e482f82e5146601fe9198ff1068601fa02cc06700061c6c01280ef240a26a2004c0670352003c75d87970f5a1c043ca87850106001426482270022002402c8085011e06ec8c9400980ce004420584170f321e0404180991296002404b89548133019c008840b082e1e643c09205140600245198097a4ce104c8c2818303be0ac2047c05922da0212041c067000603bc0194067800626940b989590022023c0ed803b001e020c7cb873f0f5a1cf439a82c71ee6288400189a503a606942268055011228d403e834300ce052c0c292330bde084a047c03b001e020c7cb873f0f5a1cf439a87450e760b1c7b98a21000626940e984131462004479b844d146a0d0c044923300f90226314808e810703bc51e407f92a24814511400f801e022406a8047800a208c00b804680cf312c09782050255003e324800f000a074c029c2f1049e0036027800c80670b8c03e8053006601640448a1d00ce02644af406780b20ae402b8f468067014c03e806700fe00cc04b80bf1f36032203fc2e300fa18a4041807f129e0b042258f8b0f2a1e5c0e987350f5a023e07485b31d9101fe03f808b888e0042041c2e3104e01f404281d3073901fe15d8f4680cf05cc029c2e3062e26a438d80ab233e3f3403383ff087200940e8872a80430084029407d80fa283400b8a0880fb28240778a0f00fa036406082e301322814902894c80fb000c4ce405380f6290a023c0ef006b3e5450d815712ba00d400884491e8e020c15c8a0d0176074c14485d10241005e1718053008e02ac00b800e80a70b8c03f801700a602aa00bc411233e01f400b407fa3ea003a023c02103a6055c17186b1000a16cc008840d008e032407187b10f321f4c0be80c7035a036403f808f049d011e008840d008d005e010815705c602ac0018017004a266c15c899d224e0644776407d808e014e01080050cde0da40028ffa808f00d42d988ee80430b8c01a807b143a022420883a9233e0a64501804712be0084045404785860ae44d48819141d00d601a807b00b210447ca805302ae021401986af000a000c38d8ffb011e01fc060881900fa176c14c801109de011a03fc2b9026637f40084017835200142ed8299166e005c854407b80f601fc001871a80ff01ec03f8173010901fe03d82e3059a014a03dc07f01b601ec0418099817a008404d81230405020e00189a680ff01fc03d81a70106104401081390f361e843dc874701160264599820705be0a644cd89f90152080a04cc2030132026c055c003133d026609180bd09de20244cf408b835604541708e6a8107038c0d581a70822347c06381151cd6018417080b31daa4062010c0b3014e20041ff8061004101fe767807b80f62574064882b105a069c355841109de405c71691ed0f3616dc2da87b90e1620242c0870d004a19340e581d319d101ee171807b059a038a03dc2e30c92481450d841109de44bc8f64067800648144cf40578892004202acf970e8a1cec38182c7089a189c1bb815d078e3f6a00fc01f008612ec8198321023501362008008808f103485087b0807f420428e9232805701942bb80d102b6178c15f4027805201a403582ff01fa473413f4019839e171c073401788721462009c55d0e521f143e581270b09003e0518003800600143e88d4300fe089400780dd01960da40db400f8256000c0028d430fa2012c1128365001e055c0b583690cde006c45d82350749003e00180050fa2350c02782888007000c0028225116e22e401f88ed00fe00a40e04003800a0404026801700520264014801707fe0134047804b003607bc1b2802b06b60da48d68af316e2000c0078c15182e1d540aa80128007011c59e802702aa000c37986f70dea1be437d87570f1a1b743a887cd00ce0554254864d08aa3a342e0847b0d621dcc02b8d8708fe02d419e4017802e00a40268055002e325c014804b182a006c0f784bd067e0d0426b8d83003217dc25488cd05060c4c6bc401787fe013400b801b03de12f419f834109ae0064077836505060c4c738836902320f840874017809a012c1178029007e08941b2801717f230846078c171c6223b40a78369183e051c17c8c2504fa304200bc04d009608bc014803f044a01ec6a0801711d901ee026804b045e0d9401483691dd21ed4577404d809a01ec021813080f7012c0148239008622ea026c07b009607cc19f82fd14f6013418f8c6f047235d203dc7d10052089409b80cd116a006c0fd80ab0106022c03d81ed01f501ee45a8137019a01ec271838d00c902ae12d851b015503360778137019a0c8401640cd8fa200a40258a7b009a0c7c0668b71005635d40508c6e819b0a0c09b8413116a0894066851d06e6029437f8eed093e0ecc6264137820200143e8413180522bc2026c04d182903a60748f9c825f077c107412d8e9a0192093c4e703b2085a007cc2517f2))) (q (q (ReplayFast.packedGroup 5 0x3c0e385cb029a1c3c3d9800d002a19240778157006204b4297816b0a060a2417b801103fd00560068013025a005401c802b02d50056171800d0026071c007811900a201940688577025a0a2413f801900d609bc03c849f004e11cc1388390801b000c007814d0e1e1ecc00281c70b96004c006864901de055c02580650a5e140c144816503fe004402082f70102032a008c2e9042d0036001800f029a1c343ab8013000a0034018806506ea0da41ad813d0006032c049816b00de0054284833d16ca361a006c079002601940368003000a003c03081c7004a0b8c13f82f7001a00441ff81428023099c03180a30002157403080d7009208441358e2d0f49003610b82e3014a003482f845f05260b9401f400d800600940008005014a132c2e380eb0f76004400683ff014e00541ab8897042d003600180a30aba003410b86d103b201d44e44013801e01b4009821702ee005a009c00f0026027c00281c7002e09fc178821700d2081405d8140802f004c0368005009e0bc2009c005038e093a008c0071f9a00ba005c03d0fb20494005400f838e003c27b84fd00da183400d86130226171c053847d088200442e38113000a01ac03283690216034c93580f9057e0442008c01b014e0014032804101a5003e002800f038e040c198800300d6139c030806500da006c25c82ed01e60074053820109aa01c40ad81bf022e093c0ce81b30146017c09480c5016d003e0f88118801b03dc04e8f130161002609c879d00250006004800f00f642ec0108001015602bc00780090002253c7c587990f0201ec01080ab0c92008c00680010156004411389fb21020ab450a9267002d008e001803280430024007807b217600140008ffb0155005e0268a12801f002400082e3008e2872004c00105c6285a000c0090042005c007801100aa015c16d8003134a00d40008971035a27fc01d829906e21d043e985428003004416d80030012008400b89a5006a256401d81a5000a047c3a28703000228d409a8443021a057a000c0090042005c007803512b2004400189a500aa015c0e9800500b201f422b80b9000245e47dd82990ba227fc078850b004602b428188f7077e21c2000cd011baa016c256870f0f660004282852e80b30b6c0048021002e00ec0d2811f0e821f4c00189a500aa015c00781ad0a8627fa02ac0090042005c01a8959007606947cb82c70e7e1eb402c801100aa113407a8a3500fa1c144ff82991ba5016600180090042005c4d2800f006a25647cb873d0e6a1cfc3d682c703a610e4044807d0c92004422f87050f8627fa01ac0030012008400b81731349008651d80350041) (ReplayFast.packedGroup 4 0xa40eb81d500863bb4400800d1832273c722816700ba138c7ea83f107de411c1c481c502c6009400c90c9030e009c01880451ce219848bf4027802e00a460c84e3009648644eb912b24c201dc0198a81117604c405082d48033005c3dd845f16c500362098bd28003005c0018065042e028c1ff81fd005600f4030806b0246006400684ef0072000415f838b004d00662098fd50019001e00b8003014621ac00b80030146001c00480b08027007c0118329063600640c68012802f074c00b80370512006c25c835b0076029c0164037802e0a24039824e805b0414032401783fa00ac00e802d002e008419390350045005e0fe806b05c6085c00b803b023a0494011800d0332138c82c83ef0186070c0088005010e0f140d78044805b07f400b802b003a00540168ddd0bfa008c01b800d01c20c9c0cc801107d20082005c3270016008a01ec11d005900ee0e980ef000a014a01cc25104210036006889c806b003444f400184f20002019c251208100c61378000805f3f94000402b801a33da011c00d19d500860068cf2803b00346434019801a2ff200bc00d19cd00560068cfa802700346764011801a33c2007c55d07761dac3928a7c801b004400681c7001d004600681c703f9003e06f8288801b003c0069035005900360098003000a)) (q (ReplayFast.packedGroup 2 0x740118015006a02540b380ed0021001e00b800500ca000c000801f01460ffc0fa802f001a001c072833f2352041c0048148800f005c00180a30aba000400d801f09ce0ffc20980ef000e003c8e38e710f7e05841cb8781011a26ca006c017014a0562002c0010036033a000c017042e000c00280650002) (ReplayFast.packedGroup 1 0xb8c00180010201000e001800100260082001c0010256000c00080290042001400080290042002c0154005802e2362000c0010036007c002800703de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25924 : (runProg 6 (evenMask 217) (s25924,get4 s25924 0) p25924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h84 h88 h90 h92 h94 h100 h102 h104 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25924 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3954,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,Z5440,Z1025,Z1025⟩,⟨Z2243,Z6755,Z2243,Z2243⟩,⟨Z3091,Z7736,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z227 65),Z4440,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5752,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u49 Z2524 49),(R Z6990 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4795 u112 112),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1737 u38 38),(R Z6120 u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2694 u100 100),(R (R Z7227 u92 92) u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3452⟩,⟨⟨(R u15 Z741 15),(R Z5173 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2002 u40 40),(R (R Z6396 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4048,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1074,(R Z5484 u112 112),Z1074,Z1074⟩,⟨Z2318,(R (R Z6803 u24 24) u88 88),Z2318,Z2318⟩,⟨(R Z3122 u92 92),Z7765,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u102 Z286 102),Z4512,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1452,(R Z5850 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R Z4879 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1826 36),(R Z6168 u74 74),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2753,Z7284,Z2753,Z2753⟩,Z3527⟩,⟨⟨(R u15 Z761 15),Z5319,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2095,Z6546,Z2095,Z2095⟩,⟨(R u113 Z2943 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4180,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z5507,Z1112,Z1112⟩,⟨Z2354,Z6853,Z2354,Z2354⟩,⟨(R u127 Z3164 127),Z7837,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4648,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1510,Z5991,Z1510,Z1510⟩,⟨(R u113 Z2573 113),(R Z7135 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z648 79),Z5083,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1897,Z6226,Z1897,Z1897⟩,⟨(R u102 Z2791 102),(R (R Z7408 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5361,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2143,Z6587,Z2143,Z2143⟩,⟨(R Z2990 u26 26),(R (R Z7565 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4312,Z141,Z141⟩,⟨(R Z1179 u88 88),(R Z5691 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6913,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3215⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4704,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1631 u24 24),Z6062,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3375⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5115,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6363 u24 24) u88 88),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2823 63),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3656⟩,⟨⟨(R u84 Z949 84),(R Z5404 u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2210,Z6683,Z2210,Z2210⟩,⟨(R u63 Z3037 63),(R Z7684 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3988,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R Z5450 u112 112),Z1051,Z1051⟩,⟨(R u36 Z2250 36),Z6761,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3096,Z7740,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z238 65),(R Z4456 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R Z5824 u112 112),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z7042 u74 74) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z512,Z4801,Z512,Z512⟩,⟨(R u36 Z1771 36),(R Z6131 u74 74),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2707 49),Z7252,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3464⟩,⟨⟨(R u79 Z745 79),(R Z5177 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2009 104),Z6439,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2886,(R (R Z7525 u24 24) u88 88),Z2886,Z2886⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z5490 u106 106) u112 112),Z1082,Z1082⟩,⟨Z2331,Z6812,Z2331,Z2331⟩,⟨(R u63 Z3128 63),Z7772,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z290,Z4532,Z290,Z290⟩,⟨Z1490,(R Z5857 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2546 49),(R (R Z7108 u74 74) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R Z4888 u106 106),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u36 Z1833 36),(R (R Z6180 u24 24) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2774 u38 38),Z7291,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3542⟩,⟨⟨(R u15 Z768 15),Z5326,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2107,Z6551,Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R (R Z7552 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4264,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1125 u88 88),Z5597,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2361,Z6873,Z2361,Z2361⟩,⟨Z3177,Z7843,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4659 u106 106) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1520,Z6019,Z1520,Z1520⟩,⟨(R u113 Z2577 113),(R Z7144 u74 74),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3317⟩,⟨⟨(R u79 Z659 79),Z5087,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1905 102),Z6275,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2795 102),Z7484,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3620⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5369 u112 112),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2147,Z6607,Z2147,Z2147⟩,⟨(R u90 Z2998 90),Z7620,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3842⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4340,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1259 u26 26),Z5706,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u1 Z408 1),(R Z4720 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1659,Z6087,Z1659,Z1659⟩,⟨Z2652,(R (R (R Z7204 u24 24) u88 88) u94 94),Z2652,Z2652⟩,Z3392⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5127,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6370 u24 24) u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3666⟩,⟨⟨Z961,Z5409,Z961,Z961⟩,⟨Z2217,Z6712,Z2217,Z2217⟩,⟨(R u127 Z3051 127),(R Z7692 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R Z5457 u106 106),Z1058,Z1058⟩,⟨(R u36 Z2259 36),(R (R Z6793 u24 24) u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3105,Z7754,Z3105,Z3105⟩⟩,⟨⟨Z258,Z4472,Z258,Z258⟩,⟨(R Z1388 u92 92),(R Z5841 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2532 113),(R Z7062 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4809 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1808,(R Z6139 u74 74),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z7260,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3493⟩,⟨⟨(R u79 Z749 79),(R Z5187 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6503 u94 94),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 Z2897 104),(R (R Z7529 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4140,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1086,(R Z5495 u112 112),Z1086,Z1086⟩,⟨Z2343,(R (R Z6818 u92 92) u94 94),Z2343,Z2343⟩,⟨(R u63 Z3139 63),Z7788,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z294,Z4548,Z294,Z294⟩,⟨(R Z1496 u94 94),(R Z5864 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2550 49),(R (R Z7126 u74 74) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z618,(R Z4900 u112 112),Z618,Z618⟩,⟨(R (R u36 Z1843 36) u40 40),Z6199,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R Z2779 u38 38),Z7356,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3585⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5345 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2131 u106 106),Z6558,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,(R (R Z7557 u24 24) u88 88),Z2961,Z2961⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4288 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5637 u106 106),Z1129,Z1129⟩,⟨(R Z2370 u38 38),Z6879,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,Z7852,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z346 79),(R Z4672 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6034,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7162 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3323⟩,⟨⟨Z688,Z5094,Z688,Z688⟩,⟨Z1912,(R (R Z6294 u24 24) u88 88),Z1912,Z1912⟩,⟨(R u102 Z2799 102),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3637⟩,⟨⟨(R Z889 u26 26),(R Z5393 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2151,Z6623,Z2151,Z2151⟩,⟨(R u90 Z3009 90),(R (R Z7634 u92 92) u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4356 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1267 90),(R Z5733 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2476 u40 40),(R (R Z6951 u24 24) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u65 Z446 65),Z4752,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6100,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2669 u20 20),(R (R Z7209 u24 24) u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3399⟩,⟨⟨(R u15 Z728 15),Z5136,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1970 102),(R (R Z6384 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2847 127),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3684⟩,⟨⟨(R u84 Z1006 84),(R Z5414 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2224,Z6725,Z2224,Z2224⟩,⟨(R u127 Z3062 127),(R Z7700 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1069,Z5461,Z1069,Z1069⟩,⟨Z2300,(R (R Z6797 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3114,Z7759,Z3114,Z3114⟩⟩,⟨⟨(R u102 Z277 102),Z4496,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1401,(R Z5846 u106 106),Z1401,Z1401⟩,⟨(R u113 Z2537 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z550 79),(R Z4831 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1815 u100 100),(R Z6155 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z7279,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3517⟩,⟨⟨(R u79 Z753 79),Z5192,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2084,(R Z6519 u94 94),Z2084,Z2084⟩,⟨Z2912,(R (R Z7534 u24 24) u88 88),Z2912,Z2912⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4164 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,(R Z5503 u112 112),Z1096,Z1096⟩,⟨Z2348,Z6845,Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z7812,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4632,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1503,(R Z5959 u74 74),Z1503,Z1503⟩,⟨(R u113 Z2569 113),(R Z7131 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z643,Z5077,Z643,Z643⟩,⟨(R Z1892 u38 38),Z6215,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2787 102),(R (R Z7401 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5352,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2139,Z6566,Z2139,Z2139⟩,⟨Z2977,(R (R Z7561 u24 24) u88 88),Z2977,Z2977⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4300 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z5661,Z1167,Z1167⟩,⟨(R u102 Z2383 102),(R Z6899 u74 74),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3201⟩,⟨⟨(R Z375 u40 40),Z4688,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6047 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z7167 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3327⟩,⟨⟨Z692,(R Z5098 u112 112),Z692,Z692⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6350 u24 24) u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2811 63),(R (R Z7497 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3644⟩,⟨⟨Z917,(R (R Z5399 u106 106) u112 112),Z917,Z917⟩,⟨Z2155,Z6667,Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z7651 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4364,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,(R Z5737 u106 106),Z1280,Z1280⟩,⟨(R u49 Z2510 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z452 65),Z4784,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6108 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,(R (R Z7213 u24 24) u88 88),Z2684,Z2684⟩,Z3417⟩,⟨⟨(R u15 Z734 15),Z5145,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1990,(R (R Z6390 u24 24) u88 88),Z1990,Z1990⟩,⟨Z2855,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2855,Z2855⟩,Z3704⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5431,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2238,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2238,Z2238⟩,⟨Z3080,(R Z7722 u94 94),Z3080,Z3080⟩,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,Z5442,Z1038,Z1038⟩,⟨(R u36 Z2244 36),Z6758,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3092,Z7737,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z232 65),(R Z4444 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R Z5819 u106 106) u112 112),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94)⟩,⟨(R u113 Z2525 113),Z6995,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3244 63)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4796,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6124 u74 74) u92 92),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2700,(R Z7236 u92 92),Z2700,Z2700⟩,Z3456⟩,⟨⟨(R u79 Z742 79),(R (R Z5174 u106 106) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2004 104),(R (R Z6398 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7521 u24 24) u88 88) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3721⟩⟩,⟨⟨⟨Z35,Z4125,Z35,Z35⟩,⟨Z1075,Z5487,Z1075,Z1075⟩,⟨Z2319,(R (R Z6804 u24 24) u88 88),Z2319,Z2319⟩,⟨(R Z3123 u92 92),Z7766,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z287,Z4524,Z287,Z287⟩,⟨Z1456,(R Z5851 u106 106),Z1456,Z1456⟩,⟨(R u49 Z2543 49),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 Z600 76),(R (R Z4885 u106 106) u112 112),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u36 Z1827 36),Z6174,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2755,Z7287,Z2755,Z2755⟩,Z3531⟩,⟨⟨(R u15 Z762 15),(R Z5320 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2102,Z6547,Z2102,Z2102⟩,⟨(R u113 Z2946 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4184,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5508,Z1121,Z1121⟩,⟨Z2355,Z6855,Z2355,Z2355⟩,⟨(R u127 Z3165 127),Z7838,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4652 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1514,Z5999,Z1514,Z1514⟩,⟨(R u113 Z2574 113),(R Z7136 u74 74),(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z656 79),(R Z5084 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1899 102),Z6227,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2792,(R (R Z7409 u24 24) u88 88),Z2792,Z2792⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5362,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2144,Z6591,Z2144,Z2144⟩,⟨(R Z2991 u26 26),(R (R Z7566 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3830⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4320,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1180 u88 88),(R Z5692 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6914,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3217⟩,⟨⟨(R u104 Z392 104),Z4708,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6063,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2636 113),Z7198,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3376⟩,⟨⟨(R Z719 u74 74),Z5116,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6364 u24 24) u88 88),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2824 63),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3661⟩,⟨⟨(R u84 Z950 84),Z5405,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2211,Z6691,Z2211,Z2211⟩,⟨(R u127 Z3045 127),(R Z7688 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1052,Z5451,Z1052,Z1052⟩,⟨(R u36 Z2253 36),Z6762,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3097,Z7744,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z239 65),Z4460,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z5828 u112 112),Z1341,Z1341⟩,⟨(R u113 Z2529 113),(R Z7044 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z524 15),Z4802,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u36 Z1772 36),(R Z6132 u74 74),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2712 49),Z7254,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3467⟩,⟨⟨(R u79 Z746 79),(R Z5179 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2010 104),(R Z6483 u92 92),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2888 104),(R (R Z7526 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4129,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1083,(R Z5491 u106 106),Z1083,Z1083⟩,⟨Z2338,Z6813,Z2338,Z2338⟩,⟨(R u63 Z3136 63),Z7782,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4536,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1491,(R Z5858 u112 112),Z1491,Z1491⟩,⟨(R u49 Z2547 49),(R (R Z7112 u74 74) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R Z4890 u112 112),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u36 Z1834 36),Z6194,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2776 u38 38),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3543⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5340,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2108,Z6553,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4268,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5601 u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2364,Z6874,Z2364,Z2364⟩,⟨Z3194,Z7845,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4660 u106 106) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6023,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2593,(R Z7151 u74 74),Z2593,Z2593⟩,Z3318⟩,⟨⟨(R u79 Z660 79),Z5089,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1906 102),Z6279,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z7485,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3632⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z5370,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2148,Z6611,Z2148,Z2148⟩,⟨Z3002,Z7624,Z3002,Z3002⟩,Z3847⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4344 u106 106),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u90 Z1262 90),Z5707,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u1 Z414 1),Z4724,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,(R (R Z7205 u24 24) u88 88),Z2658,Z2658⟩,Z3393⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5131 u106 106),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6371 u24 24) u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2840 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3668⟩,⟨⟨Z969,Z5410,Z969,Z969⟩,⟨Z2218,(R Z6713 u74 74),Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z7693 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4020,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1059,Z5458,Z1059,Z1059⟩,⟨(R u76 Z2278 76),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3108,Z7755,Z3108,Z3108⟩⟩,⟨⟨Z261,Z4484,Z261,Z261⟩,⟨(R Z1389 u92 92),(R (R Z5843 u106 106) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2533 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4810,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1812 u100 100),(R Z6140 u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),Z7261,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3495⟩,⟨⟨(R u79 Z750 79),(R Z5188 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6504 u94 94),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 Z2899 104),(R (R Z7530 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4144,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,Z5498,Z1093,Z1093⟩,⟨Z2344,(R Z6835 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z7790,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,Z4552,Z300,Z300⟩,⟨(R Z1497 u94 94),(R Z5865 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2551 49),(R (R Z7127 u74 74) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z621 15),Z5073,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨Z2781,(R (R Z7398 u24 24) u88 88),Z2781,Z2781⟩,Z3587⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5348 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2133 u106 106),Z6559,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R (R Z7558 u24 24) u88 88),Z2965,Z2965⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4292,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1150 u24 24),(R Z5656 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2372 u38 38),Z6882,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3198⟩,⟨⟨Z349,Z4676,Z349,Z349⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6042,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R Z7163 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3324⟩,⟨⟨Z689,(R Z5095 u106 106),Z689,Z689⟩,⟨Z1923,(R (R Z6295 u24 24) u88 88),Z1923,Z1923⟩,⟨Z2801,(R (R Z7491 u24 24) u88 88),Z2801,Z2801⟩,Z3639⟩,⟨⟨(R u90 (R u84 Z901 84) 90),Z5394,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨Z2152,Z6624,Z2152,Z2152⟩,⟨(R Z3012 u106 106),(R (R Z7639 u92 92) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4357,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1268 90),(R (R Z5734 u106 106) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2477,(R (R Z6953 u24 24) u88 88),Z2477,Z2477⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z447 65),Z4753,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6102 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R (R Z7210 u24 24) u88 88),Z2678,Z2678⟩,Z3412⟩,⟨⟨(R u15 Z730 15),Z5137,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1975 102),(R (R Z6386 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2849 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3686⟩,⟨⟨(R u84 Z1012 84),Z5415,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2229,Z6727,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z7701 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4036 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z5462,Z1070,Z1070⟩,⟨Z2312,(R (R Z6800 u24 24) u88 88),Z2312,Z2312⟩,⟨(R Z3119 u92 92),Z7760,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z281,(R Z4500 u112 112),Z281,Z281⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R Z5847 u106 106) u112 112),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨(R u113 Z2538 113),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z551 79),Z4837,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1820 36),(R Z6159 u74 74),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2744 113),Z7280,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3521⟩,⟨⟨(R u79 Z757 79),Z5314,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2086,(R Z6527 u94 94),Z2086,Z2086⟩,⟨(R u49 Z2920 49),(R (R Z7535 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4168,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1100 u24 24),(R Z5504 u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2349,Z6847,Z2349,Z2349⟩,⟨(R u127 Z3154 127),Z7833,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4636 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1504,Z5963,Z1504,Z1504⟩,⟨(R u113 Z2570 113),(R Z7132 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z645 79),Z5080,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1893 u38 38),Z6219,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2788,(R (R Z7402 u24 24) u88 88),Z2788,Z2788⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5356 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2140,Z6568,Z2140,Z2140⟩,⟨Z2979,(R (R Z7562 u24 24) u88 88),Z2979,Z2979⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4304,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z5662,Z1168,Z1168⟩,⟨Z2384,(R (R Z6903 u24 24) u88 88),Z2384,Z2384⟩,Z3208⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4692,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1606,(R (R Z6048 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z7168 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3328⟩,⟨⟨Z693,Z5099,Z693,Z693⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2814 63),(R (R Z7499 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3645⟩,⟨⟨Z937,(R Z5400 u106 106),Z937,Z937⟩,⟨Z2156,Z6670,Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R Z7665 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4368,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1287,(R Z5747 u112 112),Z1287,Z1287⟩,⟨(R u49 Z2511 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z455 u74 74),Z4786,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1712,(R (R (R Z6114 u24 24) u74 74) u88 88),Z1712,Z1712⟩,⟨(R u84 Z2686 84),(R (R Z7214 u24 24) u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3418⟩,⟨⟨(R u15 Z735 15),Z5146,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1993,(R (R Z6392 u24 24) u88 88),Z1993,Z1993⟩,⟨Z2859,(R (R (R Z7517 u24 24) u88 88) u94 94),Z2859,Z2859⟩,Z3708⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z5432,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2240,(R Z6746 u74 74),Z2240,Z2240⟩,⟨Z3085,(R Z7723 u94 94),Z3085,Z3085⟩,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3970,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,Z5443,Z1046,Z1046⟩,⟨(R u36 Z2247 36),Z6759,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3094,Z7738,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z233 65),Z4448,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),(R Z5820 u106 106),(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u113 Z2526 113),Z7032,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z484 u26 26),Z4797,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1765,(R (R Z6127 u74 74) u94 94),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R Z7244 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3458⟩,⟨⟨(R u79 Z743 79),(R Z5175 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2006 104),(R (R Z6399 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7522 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4126,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5488 u106 106),Z1076,Z1076⟩,⟨Z2327,(R (R Z6805 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3124,Z7767,Z3124,Z3124⟩⟩,⟨⟨(R u102 Z288 102),(R Z4525 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1470,(R Z5852 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3264⟩,⟨⟨(R u76 Z609 76),(R Z4886 u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u36 Z1828 36),(R (R Z6178 u24 24) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2766,Z7288,Z2766,Z2766⟩,Z3536⟩,⟨⟨(R u15 Z766 15),(R Z5323 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,Z6548,Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4188,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5587,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2358,Z6859,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z7839,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4656 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1515,Z6011,Z1515,Z1515⟩,⟨(R u113 Z2575 113),(R Z7140 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z657 79),Z5085,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1900 102),(R (R Z6238 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),Z7449,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5365,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2145,Z6595,Z2145,Z2145⟩,⟨Z2992,Z7601,Z2992,Z2992⟩,Z3831⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4324,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1181,(R Z5694 u112 112),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6932 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3220⟩,⟨⟨(R Z400 u88 88),(R Z4712 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1655 u92 92) u94 94),Z6071,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2645,(R (R Z7202 u24 24) u88 88),Z2645,Z2645⟩,Z3378⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z5120 u106 106),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6366 u24 24) u88 88),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2826 63),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3663⟩,⟨⟨(R u84 Z951 84),Z5406,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2212,Z6695,Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R Z7689 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4000,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,Z5452,Z1053,Z1053⟩,⟨Z2254,Z6763,Z2254,Z2254⟩,⟨Z3099,Z7746,Z3099,Z3099⟩⟩,⟨⟨Z244,Z4464,Z244,Z244⟩,⟨Z1343,(R (R Z5839 u106 106) u112 112),Z1343,Z1343⟩,⟨(R u113 Z2530 113),(R Z7050 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z525 15),(R Z4806 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u36 Z1773 36),(R Z6135 u74 74),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2719 49),Z7255,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3488⟩,⟨⟨(R u79 Z747 79),(R Z5183 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R Z6494 u94 94),Z2029,Z2029⟩,⟨(R u104 Z2891 104),(R (R Z7527 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4131,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,(R Z5492 u106 106),Z1084,Z1084⟩,⟨Z2340,Z6814,Z2340,Z2340⟩,⟨(R u63 Z3137 63),Z7783,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4540 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1494 u94 94),(R Z5859 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2548 49),(R (R Z7117 u74 74) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4894 u112 112),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u36 Z1838 36),Z6195,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2777 u38 38),(R (R Z7311 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3553⟩,⟨⟨(R u79 Z786 79),Z5341,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2122,Z6554,Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4272,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1127 u94 94),(R (R Z5634 u106 106) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2367,Z6875,Z2367,Z2367⟩,⟨Z3195,Z7847,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z343 79),(R Z4664 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6031 u74 74),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7158 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3320⟩,⟨⟨Z669,Z5090,Z669,Z669⟩,⟨(R u102 Z1907 102),Z6283,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2797,Z7486,Z2797,Z2797⟩,Z3633⟩,⟨⟨(R Z887 u20 20),Z5371,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2149,Z6615,Z2149,Z2149⟩,⟨(R u90 Z3004 90),Z7629,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3848⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4348,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u90 Z1264 90),(R Z5725 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u1 Z415 1),Z4728,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6095,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2661 36),(R (R Z7206 u24 24) u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3395⟩,⟨⟨(R u15 Z726 15),(R Z5134 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1968 102),(R (R Z6378 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3670⟩,⟨⟨(R u84 Z999 84),(R Z5412 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2219,Z6714,Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R Z7694 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,Z5459,Z1063,Z1063⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3109,Z7757,Z3109,Z3109⟩⟩,⟨⟨(R Z270 u38 38),(R Z4488 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1390 u92 92),(R Z5844 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2534 113),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4811,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1813 u100 100),(R Z6147 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),Z7262,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3496⟩,⟨⟨(R u79 Z751 79),(R Z5189 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6511 u94 94),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u104 Z2902 104),(R (R Z7531 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1094,(R Z5499 u112 112),Z1094,Z1094⟩,⟨Z2345,Z6839,Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z7793,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4624 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1499,(R Z5869 u112 112),Z1499,Z1499⟩,⟨Z2567,(R Z7128 u74 74),Z2567,Z2567⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z622 15),Z5075,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1885,Z6203,Z1885,Z1885⟩,⟨(R u102 Z2782 102),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3589⟩,⟨⟨(R u79 Z792 79),Z5349,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2134 u106 106),Z6562,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2966,(R (R Z7559 u24 24) u88 88),Z2966,Z2966⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z5659 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2374 u38 38),(R (R (R Z6887 u24 24) u74 74) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3199⟩,⟨⟨Z353,(R Z4680 u112 112),Z353,Z353⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6043,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7164 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3325⟩,⟨⟨Z690,Z5096,Z690,Z690⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6310,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2806,(R (R Z7495 u24 24) u88 88),Z2806,Z2806⟩,Z3641⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z5395,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2153,Z6659,Z2153,Z2153⟩,⟨Z3018,(R (R Z7641 u92 92) u94 94),Z3018,Z3018⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4359,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1271 90),(R Z5735 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2478 u40 40),(R (R Z6954 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z449 65),Z4757,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6103 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2680 84),(R (R Z7211 u24 24) u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3413⟩,⟨⟨(R u15 Z731 15),(R Z5141 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R (R Z6387 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3697⟩,⟨⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5416,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z2236,Z6729,Z2236,Z2236⟩,⟨Z3068,(R Z7702 u94 94),Z3068,Z3068⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4040,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1071,Z5463,Z1071,Z1071⟩,⟨Z2316,(R (R Z6801 u24 24) u88 88),Z2316,Z2316⟩,⟨(R Z3120 u92 92),Z7762,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u102 Z282 102),Z4504,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z5848 u106 106) u112 112),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u113 Z2540 113),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),(R Z4852 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1821 36),(R Z6163 u74 74),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),Z7282,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3524⟩,⟨⟨Z758,Z5315,Z758,Z758⟩,⟨Z2087,Z6535,Z2087,Z2087⟩,⟨(R u49 Z2921 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4172,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R Z5505 u112 112),Z1108,Z1108⟩,⟨Z2351,Z6851,Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z7834,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4640,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1508,(R (R Z5974 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u113 Z2571 113),(R Z7133 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z646 79),(R Z5081 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1894 u38 38),Z6222,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z7403 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5359 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,Z6571,Z2141,Z2141⟩,⟨(R Z2988 u26 26),(R (R Z7563 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4306,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),(R (R Z5689 u106 106) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2394 102),(R Z6906 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3209⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4696 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1629,(R Z6059 u94 94),Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z7169 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3352⟩,⟨⟨Z694,Z5100,Z694,Z694⟩,⟨(R u102 Z1957 102),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),(R (R Z7500 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3647⟩,⟨⟨(R Z941 u20 20),(R Z5401 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2162,Z6675,Z2162,Z2162⟩,⟨(R u63 Z3031 63),(R Z7677 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4424,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1323 90),(R Z5749 u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2512 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4788,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u36 Z1726 36),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u84 Z2688 84),Z7218,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3420⟩,⟨⟨(R u15 Z737 15),Z5147,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1999 u40 40),(R (R Z6394 u24 24) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2860,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2860,Z2860⟩,Z3716⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R Z5436 u106 106),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨Z2241,(R (R Z6750 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3086,(R Z7724 u94 94),Z3086,Z3086⟩,(R Z3946 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3980,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1048,(R Z5447 u106 106),Z1048,Z1048⟩,⟨Z2248,Z6760,Z2248,Z2248⟩,⟨Z3095,Z7739,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z237 65),Z4452,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u94 94),(R Z5821 u106 106),(R (R u90 (R Z1339 u74 74) 90) u94 94),(R (R u90 (R Z1339 u74 74) 90) u94 94)⟩,⟨(R u113 Z2527 113),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4800,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u36 Z1770 36),(R Z6130 u74 74),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),Z7248,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3460⟩,⟨⟨(R u79 Z744 79),(R Z5176 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2007 104),(R (R Z6400 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7523 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4127,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1081,(R Z5489 u106 106),Z1081,Z1081⟩,⟨Z2328,Z6809,Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z7768,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4528 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1471,(R Z5853 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2545 49),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R Z4887 u106 106),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u36 Z1832 36),(R (R Z6179 u24 24) u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2768,Z7290,Z2768,Z2768⟩,Z3538⟩,⟨⟨(R u15 Z767 15),Z5325,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2105,Z6550,Z2105,Z2105⟩,⟨(R u113 Z2952 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4256,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5591 u106 106),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2360,Z6872,Z2360,Z2360⟩,⟨Z3175,Z7841,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4657 u106 106) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1516,Z6015,Z1516,Z1516⟩,⟨(R u113 Z2576 113),(R Z7141 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z658 79),Z5086,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1901 102),Z6255,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2794,Z7459,Z2794,Z2794⟩,Z3619⟩,⟨⟨Z864,(R Z5366 u106 106),Z864,Z864⟩,⟨Z2146,Z6600,Z2146,Z2146⟩,⟨(R u90 Z2995 90),Z7602,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4328,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1235,(R Z5704 u112 112),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6942,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3224⟩,⟨⟨Z406,(R Z4716 u112 112),Z406,Z406⟩,⟨(R (R Z1656 u88 88) u94 94),Z6072,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2647,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2647,Z2647⟩,Z3380⟩,⟨⟨(R Z721 u94 94),Z5126,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6367 u24 24) u88 88),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3665⟩,⟨⟨(R u84 Z952 84),(R Z5408 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2214,Z6703,Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R Z7691 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1057,Z5453,Z1057,Z1057⟩,⟨(R u36 Z2256 36),(R (R Z6779 u24 24) u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3100,Z7747,Z3100,Z3100⟩⟩,⟨⟨Z247,Z4468,Z247,Z247⟩,⟨Z1382,(R Z5840 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2531 113),(R Z7058 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z531 15),Z4808,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1791,(R Z6136 u74 74),Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z7256,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3491⟩,⟨⟨(R u79 Z748 79),Z5186,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6495 u94 94),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2896,(R (R Z7528 u24 24) u88 88),Z2896,Z2896⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1085,(R Z5493 u106 106),Z1085,Z1085⟩,⟨Z2342,Z6815,Z2342,Z2342⟩,⟨(R u63 Z3138 63),Z7787,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4544,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1495 u94 94),(R Z5863 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z7124 u74 74) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R Z4898 u112 112),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R (R u36 Z1839 36) u40 40),Z6198,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R Z2778 u38 38),(R (R Z7316 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3559⟩,⟨⟨(R u79 Z787 79),Z5344,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2130 u106 106),Z6555,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4284,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5635 u106 106),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2369 u38 38),Z6877,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,Z7850,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z344 79),(R Z4668 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6032 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7159 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3321⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨Z1911,Z6287,Z1911,Z1911⟩,⟨(R u102 Z2798 102),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3635⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5372,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2150,Z6619,Z2150,Z2150⟩,⟨(R u90 Z3006 90),(R (R Z7633 u92 92) u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3849⟩⟩,⟨⟨⟨Z194,Z4352,Z194,Z194⟩,⟨(R u90 Z1265 90),(R Z5732 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2475 u40 40),(R (R Z6950 u24 24) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u1 Z424 1),Z4732,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6096,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),(R (R Z7207 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3397⟩,⟨⟨(R u15 Z727 15),Z5135,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1969 102),(R (R Z6383 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2846 127),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3680⟩,⟨⟨(R u84 Z1000 84),(R Z5413 u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2223,(R (R Z6717 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R Z7696 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,(R Z5460 u112 112),Z1064,Z1064⟩,⟨Z2295,(R (R Z6796 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3111,Z7758,Z3111,Z3111⟩⟩,⟨⟨(R Z272 u38 38),Z4492,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1392 u92 92),(R Z5845 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2535 113),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4812,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1814 u100 100),(R Z6148 u74 74),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z7264,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3501⟩,⟨⟨(R u79 Z752 79),Z5191,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2083,(R Z6515 u94 94),Z2083,Z2083⟩,⟨(R Z2907 u88 88),(R (R Z7533 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4160,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z5502,Z1095,Z1095⟩,⟨Z2347,Z6843,Z2347,Z2347⟩,⟨(R u127 Z3152 127),Z7795,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4628,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1502,(R Z5871 u112 112),Z1502,Z1502⟩,⟨(R u113 Z2568 113),(R Z7129 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z634 15),Z5076,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1886,Z6210,Z1886,Z1886⟩,⟨Z2783,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2783,Z2783⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5351,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2135,Z6563,Z2135,Z2135⟩,⟨Z2976,(R (R Z7560 u24 24) u88 88),Z2976,Z2976⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4298 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z5660,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z2382 102),(R Z6891 u74 74),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3200⟩,⟨⟨(R Z374 u24 24),Z4684,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6046 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z7166 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3326⟩,⟨⟨Z691,Z5097,Z691,Z691⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6343,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2808 63),(R (R Z7496 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3642⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z5397 u106 106),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2154,Z6663,Z2154,Z2154⟩,⟨(R u63 Z3023 63),(R Z7646 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4360,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R Z5736 u106 106),Z1273,Z1273⟩,⟨(R Z2479 u40 40),(R (R Z6955 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z450 65),Z4767,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6107 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2682 84),(R (R Z7212 u24 24) u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3415⟩,⟨⟨(R u15 Z732 15),(R Z5144 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1989,(R (R Z6388 u24 24) u88 88),Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3703⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z5417,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨Z2237,(R Z6731 u74 74),Z2237,Z2237⟩,⟨Z3071,(R Z7719 u94 94),Z3071,Z3071⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,(R Z5481 u106 106),Z1072,Z1072⟩,⟨Z2317,(R (R Z6802 u24 24) u88 88),Z2317,Z2317⟩,⟨(R Z3121 u92 92),Z7764,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u102 Z283 102),Z4508,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1447,(R (R Z5849 u106 106) u112 112),Z1447,Z1447⟩,⟨Z2541,(R (R (R Z7090 u24 24) u74 74) u88 88),Z2541,Z2541⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),Z4858,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1822 36),(R Z6164 u74 74),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2750,Z7283,Z2750,Z2750⟩,Z3525⟩,⟨⟨(R u15 Z760 15),Z5316,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2089,Z6539,Z2089,Z2089⟩,⟨(R u113 Z2940 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,Z5506,Z1109,Z1109⟩,⟨Z2352,Z6852,Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z7836,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4644,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1509,(R (R Z5975 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u113 Z2572 113),(R Z7134 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z647 79),Z5082,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1896 u38 38),Z6223,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,(R (R Z7407 u24 24) u88 88),Z2790,Z2790⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5360,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2142,Z6580,Z2142,Z2142⟩,⟨(R Z2989 u26 26),(R (R Z7564 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3828⟩⟩,⟨⟨⟨Z139,Z4308,Z139,Z139⟩,⟨(R Z1177 u88 88),(R Z5690 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6908,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3214⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4700,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1630 u24 24),(R Z6060 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R Z7171 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3372⟩,⟨⟨Z695,Z5101,Z695,Z695⟩,⟨(R u102 Z1960 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2820 63),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3654⟩,⟨⟨(R u84 Z948 84),(R Z5402 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2189,Z6679,Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z7683 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4428,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),Z5751,(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94)⟩,⟨(R u49 Z2518 49),(R Z6980 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z481 u12 12),(R Z4792 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u36 Z1727 36),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u84 Z2691 84),Z7224,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3445⟩,⟨⟨(R u15 Z739 15),(R Z5168 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2001 u40 40),(R (R Z6395 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3718⟩,⟨⟨Z1023,(R Z5439 u112 112),Z1023,Z1023⟩,⟨Z2242,Z6754,Z2242,Z2242⟩,⟨Z3087,(R Z7728 u94 94),Z3087,Z3087⟩,Z3950⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25924 ok25924)
