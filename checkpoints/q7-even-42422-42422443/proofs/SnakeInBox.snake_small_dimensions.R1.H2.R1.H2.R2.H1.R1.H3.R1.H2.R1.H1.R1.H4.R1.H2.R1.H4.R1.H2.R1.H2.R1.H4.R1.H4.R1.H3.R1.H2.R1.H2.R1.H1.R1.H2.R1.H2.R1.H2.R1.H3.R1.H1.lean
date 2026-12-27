import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s30630 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 107757508788272) (lf 90117)) (node (lf 8633913990596238000266) (lf 1116985074618007576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328519692063694914) (lf 9150566958536455831630) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 972854491231944716) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740152582149) (lf 3457393) (lf 7305793462074738245692) (lf 24740152582149)) (node (lf 62126769446953) (lf 9150359765465805717532) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327403610181) (lf 118760074805336) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130743) (lf 118757188632624) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028833030774806) (lf 1135001675037114412) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 106115288719529) (lf 7600842279266732589100) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 111057050353712) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 1062977065341255784) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771900466610318) (lf 981879282806915088) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 532543) (lf 981880382318870574) (lf 532543) (lf 532543)) (node (lf 7584161833) (lf 1062960569982378058) (lf 7584161833) (lf 7584161833)) (node (lf 3187075) (lf 1062960569982205988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3490121) (lf 1044956066809086000) (lf 1335435)) (node (lf 33538393350157) (lf 981880382318559256) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906463885) (lf 9150566962934502342742) (lf 15906463885) (lf 15906463885)) (node (lf 111225898279995991730552880) (lf 846753701128798220) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301985295) (lf 3391869) (lf 891820483728162884) (lf 5301985295)) (node (lf 1089973376418857106) (lf 7600923335263932383260) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 972895731106496662) (lf 105015977410596) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643749955258445950812216) (lf 882806691967041592) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 136347495596067) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648939) (lf 9150422824656682041388) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 846777891391242296) (lf 1990885) (lf 1990885)) (node (lf 141304224522429) (lf 1098971775351734308) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1466531) (lf 981884780365135888) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 7896134305132256542774) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 990910671653404760) (lf 1925227) (lf 1925227)) (node (lf 3522833) (lf 7969822193439333613606) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 9003074055346641010738) (lf 4765048839)) (node (lf 129754989961356) (lf 1116998268757737496) (lf 129754989961356) (lf 129754989961356)) (node (lf 131405532717255) (lf 860278797688422412) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 8707908114877520871436) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 107213658325008) (lf 9003002007648207601732) (lf 10134659219)) (node (lf 31339772796967) (lf 9150566931048665137180) (lf 31339772796967) (lf 31339772796967)) (node (lf 16644776150) (lf 129755190755364) (lf 16644776150) (lf 16644776150)) (node (lf 141303956185305) (lf 1062952876085444668) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914654638221) (lf 131948911722512) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 8043744281021662281772) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 891820491177246788) (lf 7315693637) (lf 7315693637)) (node (lf 974959) (lf 1044932977064558628) (lf 974959) (lf 974959))) (node (node (lf 8486322021408760414342) (lf 1135012667535654928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6778691653) (lf 9150666026733141884986) (lf 6778691653) (lf 6778691653)) (node (lf 1941613) (lf 1044916486806503436) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 846770192460939306) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885787659) (lf 3277149) (lf 7969903268128231079992) (lf 2885787659)) (node (lf 35737416622125) (lf 1080983764853276696) (lf 35737416622125) (lf 35737416622125)) (node (lf 102158438020456222074355730) (lf 1044912086343999500) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 801732003069575206) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237015) (lf 131952334995480) (lf 1044953867785797712) (lf 1237015)) (node (lf 4362543159) (lf 9297942731852075089960) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 882810541734133802) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 1098989369685868618) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 783718697226534928) (lf 221207) (lf 221207)) (node (lf 106115557187757) (lf 837765193840148526) (lf 106115557187757) (lf 106115557187757)) (node (lf 6912794663) (lf 909835982755938374) (lf 6912794663) (lf 6912794663)) (node (lf 8658067569) (lf 990895278289027108) (lf 8658067569) (lf 8658067569))) (node (node (lf 15637881001) (lf 1080983764853276688) (lf 15637881001) (lf 15637881001)) (node (lf 5436399685) (lf 9298122889031309770816) (lf 5436399685) (lf 5436399685)) (node (lf 132507057823917) (lf 747674509326467084) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244337) (lf 891806190077001770) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 108857020432432) (lf 155659)) (node (lf 33538393350187) (lf 837764092583575576) (lf 33538393350187) (lf 33538393350187)) (node (lf 99740291233317385788735498) (lf 9298276019115222040654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 6936777489418304241676) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 8707746011679214305340) (lf 9887652997285959254020)) (node (lf 91882494649641645491159056) (lf 7084333436405832597532) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 65426781003799) (lf 127553281785951) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781943) (lf 134150351650864) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 1116999921649516590) (lf 3959660571) (lf 3959660571)) (node (lf 105565532897448) (lf 9150368781461153497132) (lf 105565532897448) (lf 105565532897448)) (node (lf 17181671640) (lf 120952655151152) (lf 17181671640) (lf 17181671640)) (node (lf 114852675792886373586534460) (lf 828753594659684388) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346525) (lf 819750793317302288) (lf 4362346525) (lf 4362346525)) (node (lf 1581247) (lf 8855401021365870575662) (lf 1581247) (lf 1581247)) (node (lf 132506789404841) (lf 118753631862864) (lf 132506789404841) (lf 132506789404841)) (node (lf 3285391) (lf 129749620490276) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 6936804531906789441586) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 864791188308672536) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906611341) (lf 9150666044325327929434) (lf 15906611341) (lf 15906611341)) (node (lf 1153054011731837160) (lf 882782498147827724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 3539325) (lf 909834882237677636) (lf 13892706439)) (node (lf 7852204083) (lf 9150449837458353291292) (lf 7852204083) (lf 7852204083)) (node (lf 1777753) (lf 108858027065380) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 972878684514615352) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280076) (lf 1135039055815114787) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 7896071249239915102252) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 105015709139000) (lf 1990887) (lf 1990887)) (node (lf 139104127525053) (lf 107756703318052) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 30239724216359) (lf 864793387331960848) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445602264933595545760) (lf 8855419040162426601526) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 1062970465587028060) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 8560172046994641551398) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1630343) (lf 3359063) (lf 9002857885863061717048) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 981897974504865816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855776895174) (lf 860290892316508172) (lf 130855776895174) (lf 130855776895174)) (node (lf 16846315699) (lf 97866467393572) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 107215269134352) (lf 1044943972181082182) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7084324435803647606824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 860280998456541222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360920) (lf 945863683820109892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121508719730837) (lf 774704900767711248) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064438813) (lf 9298140892434703007788) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 107764957970500) (lf 6778560549) (lf 6778560549)) (node (lf 2105591) (lf 891813885987192868) (lf 2105591) (lf 2105591))) (node (node (lf 31338833174565) (lf 1080977167783411728) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 8043708263219759530048) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 76969035464716) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260709) (lf 1098971775351783466) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597722763) (lf 3260771) (lf 1062950674377605176) (lf 9597722763)) (node (lf 26941189333009) (lf 1135043453861691416) (lf 26941189333009) (lf 26941189333009)) (node (lf 981902380672499858) (lf 105014770171946) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754148) (lf 93468420866090) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3691175943) (lf 774711505823563816) (lf 8117540285406610391122) (lf 3691175943)) (node (lf 66524816023607) (lf 9150449844055423057960) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287716380) (lf 93464864358442) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846315739) (lf 129752305074256) (lf 16846315739) (lf 16846315739))) (node (node (lf 778263) (lf 963862685005709328) (lf 778263) (lf 778263)) (node (lf 139100906021037) (lf 7600923345159537033262) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257831) (lf 972886377539240006) (lf 15638257831) (lf 15638257831)) (node (lf 8657969217) (lf 891820483057057828) (lf 8657969217) (lf 8657969217))) (node (node (lf 58827831894059) (lf 1135039055815114768) (lf 58827831894059) (lf 58827831894059)) (node (lf 7047094343) (lf 9150666030031676768320) (lf 7047094343) (lf 7047094343)) (node (lf 16980484325) (lf 6789167508031340363788) (lf 16980484325) (lf 16980484325)) (node (lf 3506485) (lf 846774590507466800) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1098987168514752560) (lf 1204357)) (node (lf 24741897609229) (lf 1080958476085461016) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772377291) (lf 1135024762163740756) (lf 15772377291) (lf 15772377291)) (node (lf 62129856913457) (lf 7305739392490930634764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988683) (lf 3424633) (lf 8707755018878469062716) (lf 11610988683)) (node (lf 3691405331) (lf 9297942725255005323292) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038389123694614) (lf 134153237594228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440393833) (lf 891810592686915634) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361547) (lf 1080969471201902627) (lf 10537361547) (lf 10537361547)) (node (lf 136352328261800) (lf 819749695819005996) (lf 136352328261800) (lf 136352328261800)) (node (lf 17181638816) (lf 134148203995184) (lf 17181638816) (lf 17181638816)) (node (lf 139105067180253) (lf 828755793682972708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12953329821) (lf 963865983540641808) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 9298239972726016966702) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 129755190755408) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 1044956066809085988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 846774591849726002) (lf 4630814725)) (node (lf 130304812884139) (lf 1116992771199516696) (lf 130304812884139) (lf 130304812884139)) (node (lf 129757137682572) (lf 12819005535) (lf 129757137682572) (lf 129757137682572)) (node (lf 140753663525096) (lf 8117459182130410602508) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44533509398541) (lf 3441023) (lf 1098986069003206724) (lf 44533509398541)) (node (lf 4094107685) (lf 8043708243428550230044) (lf 4094107685) (lf 4094107685)) (node (lf 8120901719) (lf 115461539381284) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456441) (lf 882808890990297148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186389) (lf 95660598820880) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 927836086876094508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 1098983324787834936) (lf 1990851) (lf 1990851)) (node (lf 9445872513899808129212) (lf 120952453464100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 96218610196615) (lf 1116994970222805008) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 8855301948771138011194) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1099008059235991647) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 1044926379995037734) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 7969876246530466807864) (lf 13356032135)) (node (lf 131403384971431) (lf 119852807913496) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965263) (lf 891789698409218060) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867123) (lf 108861583835172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 136350381572112) (lf 8560262136579375169606) (lf 14161436819)) (node (lf 100617327796375) (lf 9150359772062875484200) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 882796792805621798) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302006923448) (lf 1062957274131955780) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117414157133615939732) (lf 864776894657298448) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389140541) (lf 6863008546213539004462) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 990899676537126980) (lf 16443613413) (lf 16443613413)) (node (lf 2056431) (lf 1062950674377408548) (lf 2056431) (lf 2056431))) (node (node (lf 57728185999399) (lf 119852807913488) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821735768159698950) (lf 963875879145603136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 891789696731217932) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211559) (lf 7231970447087142141994) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476787339) (lf 3228009) (lf 9002956965054864048184) (lf 11476787339)) (node (lf 62125695688721) (lf 6715389547731715719196) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133264076883) (lf 105015978131516) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 1098971777499824170) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 878301994438541356) (lf 8707908158857985982556) (lf 12282159239)) (node (lf 8120705081) (lf 1134999473396285480) (lf 8120705081) (lf 8120705081)) (node (lf 16980353243) (lf 105015306240048) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 1044950572203835474) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 1134999473395925008) (lf 1319055) (lf 1319055)) (node (lf 139101174472861) (lf 8855301942174068244526) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781927) (lf 1062958376529264710) (lf 16577781927) (lf 16577781927)) (node (lf 17249050817) (lf 1062957271447273508) (lf 17249050817) (lf 17249050817))) (node (node (lf 102816082665643) (lf 864776894657298456) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047159877) (lf 981897974504915022) (lf 7047159877) (lf 7047159877)) (node (lf 1957999) (lf 765688907835981836) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 101160438923312) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 134148203872304) (lf 1204359)) (node (lf 59926403964941) (lf 837765192095219736) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906463941) (lf 1117024657037197396) (lf 15906463941) (lf 15906463941)) (node (lf 62129722499121) (lf 8707691942095406694412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11611119757) (lf 3539321) (lf 1098981670956695612) (lf 11611119757)) (node (lf 133603213598867) (lf 837755298235498524) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 12818186276) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 1044932980017791026) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 1116998271643877440) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 9150404810258172526636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876611) (lf 105015306485810) (lf 876611) (lf 876611)) (node (lf 141304224719069) (lf 93463857414180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 319523) (lf 1135002771930857488) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241696) (lf 7896071254737473241142) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1080992019110461608) (lf 972892974609006674) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408145) (lf 1099008059235991588) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 9002893911361545863218) (lf 10000375941)) (node (lf 129754989961386) (lf 927847081589604376) (lf 129754989961386) (lf 129754989961386)) (node (lf 44535523139655) (lf 127556167467103) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 1062926485121794060) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389090458612408334) (lf 4496490512) (lf 8117540277710028996676) (lf 10035389090458612408334)) (node (lf 1387141674337452068) (lf 1080949679992766492) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 5973385241) (lf 120959097602084) (lf 5973385241) (lf 5973385241)) (node (lf 141303956283577) (lf 945859285773598780) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730843) (lf 113254932348944) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 981879282807242796) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 103360469008444) (lf 7852597349) (lf 7852597349)) (node (lf 1056887) (lf 828760191729549348) (lf 1056887) (lf 1056887))) (node (node (lf 100617059360903) (lf 963875879145439248) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 1080966172667183162) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 801722106928054284) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 8707908129171172032550) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11275387012) (lf 3490139) (lf 7969885253729721565240) (lf 11275387012)) (node (lf 1071961176664260750) (lf 981902372551442456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271052884099088) (lf 945832893937762316) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121131093) (lf 120956211920932) (lf 8121131093) (lf 8121131093))) (node (node (lf 10470203538) (lf 107214061027352) (lf 8707908146763358076998) (lf 10470203538)) (node (lf 9076653869361651925142) (lf 7084333443002902364200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 1062954526560845862) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8389615723) (lf 990900779605524550) (lf 8389615723) (lf 8389615723))) (node (node (lf 270363) (lf 1080949679992307728) (lf 270363) (lf 270363)) (node (lf 4094009373) (lf 8855256906177794457646) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 1062957271447494724) (lf 1892455) (lf 1892455)) (node (lf 1958079) (lf 909830483788398628) (lf 1958079) (lf 1958079))) (node (node (lf 57728186064937) (lf 981902372551442448) (lf 57728186064937) (lf 57728186064937)) (node (lf 963883583311200390) (lf 1135012667535818816) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 1044912086343516172) (lf 16980484331) (lf 16980484331)) (node (lf 3309867) (lf 8707709972986590625834) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13624500363) (lf 3244397) (lf 9002983986652628320312) (lf 13624500363)) (node (lf 35737416605713) (lf 774704903452196892) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327672045651) (lf 12819005520) (lf 64327672045651) (lf 64327672045651)) (node (lf 113038991888536552793096246) (lf 107762072191024) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1261038684137005078) (lf 1080958476085461027) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 35737953443865) (lf 9298275998224501112872) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353181) (lf 107758515421232) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 1062968269248233560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564827) (lf 864785690750451728) (lf 1564827) (lf 1564827)) (node (lf 1135012671898730652) (lf 8855364992568851546158) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8121032807) (lf 111057050402890) (lf 8121032807) (lf 8121032807)) (node (lf 2105585) (lf 990900775847247908) (lf 2105585) (lf 2105585))) (node (node (lf 102816082649227) (lf 774711497837576216) (lf 102816082649227) (lf 102816082649227)) (node (lf 1477237858288402500) (lf 8855401038958056620110) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 16175194347) (lf 9002776796880513089548) (lf 16175194347) (lf 16175194347)) (node (lf 3440955) (lf 1044938474622779440) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 972885277557686320) (lf 286725)) (node (lf 8633913991695749628042) (lf 1134999473395925016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175256455500754599946) (lf 9298140911126400680014) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 1044912086343614476) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 3482023) (lf 882808886426894396) (lf 24740957921293)) (node (lf 62125695639569) (lf 9297933718055750565916) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045637) (lf 118757188690008) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 120956211920944) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261056277933719577) (lf 1135014320024813612) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 136902151184567) (lf 783720898799976492) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248788697) (lf 12818448432) (lf 17248788697) (lf 17248788697)) (node (lf 114852675792889672658288700) (lf 1099005862360285288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 1080958476085461008) (lf 1318945) (lf 1318945)) (node (lf 516155) (lf 1080959575597416494) (lf 516155) (lf 516155)) (node (lf 8121032745) (lf 1098989367538212938) (lf 8121032745) (lf 8121032745)) (node (lf 3195139) (lf 118753162035236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1098999263142838320) (lf 1597579)) (node (lf 59927477755949) (lf 1080959575597105176) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906611397) (lf 9298140915524447191126) (lf 15906611397) (lf 15906611397)) (node (lf 132507192107241) (lf 8560136003903971360780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 3416479) (lf 7969885260326791331908) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 864776895999770652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108004270019068054) (lf 107764957872164) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643491687329514818043960) (lf 891813891221798968) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478020867438799962124) (lf 136347495596099) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 103916399648923) (lf 9297996777246626889772) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 882810542673657912) (lf 1876163) (lf 1876163)) (node (lf 139104664527069) (lf 97859890708516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3020234789) (lf 1080963973643681808) (lf 3020234789) (lf 3020234789)) (node (lf 141300197728417) (lf 1080963973643927606) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449976939) (lf 1044953867785855064) (lf 7449976939) (lf 7449976939)) (node (lf 3375385) (lf 8560118003799113007142) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1171591) (lf 3424597) (lf 846777890384609336) (lf 1171591)) (node (lf 1433647) (lf 1135012667535654936) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 860280996711710732) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 9003074034455920082956) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 94568939094032) (lf 8707908145663846449220) (lf 10403094675)) (node (lf 30239992635415) (lf 9150666010240467468316) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 129749620613156) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 1098981673104474172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719763613) (lf 136347495104528) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094124077) (lf 8855401020266358947884) (lf 4094124077) (lf 4094124077)) (node (lf 7315693605) (lf 891820484734795844) (lf 7315693605) (lf 7315693605)) (node (lf 974943) (lf 1098976173398310948) (lf 974943) (lf 974943))) (node (node (lf 8486322024707295297670) (lf 113255335444496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 9298239979323086733370) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 1062930885316018188) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178789) (lf 93463857463338) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033271307) (lf 3318163) (lf 945857082321141816) (lf 5033271307)) (node (lf 26941189365777) (lf 1117012562409111576) (lf 26941189365777) (lf 26941189365777)) (node (lf 133605361377491) (lf 1062926485121916940) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 846767999343362086) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691192343) (lf 131954482479128) (lf 1062977062656868432) (lf 3691192343)) (node (lf 3825655833) (lf 7600923341861002149928) (lf 3825655833) (lf 3825655833)) (node (lf 68725718556701) (lf 882798991828877354) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 115458653700176) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 864783491727163408) (lf 221199) (lf 221199)) (node (lf 106115557187741) (lf 8855274920576303972398) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040927463) (lf 108864469598278) (lf 16040927463) (lf 16040927463)) (node (lf 8658067521) (lf 1044938474622779428) (lf 8658067521) (lf 8658067521))) (node (node (lf 127555698237606) (lf 1117012562409111568) (lf 127555698237606) (lf 127555698237606)) (node (lf 5973270597) (lf 8855419045659984740416) (lf 5973270597) (lf 5973270597)) (node (lf 16980517101) (lf 8560036924712169029644) (lf 16980517101) (lf 16980517101)) (node (lf 3375413) (lf 8707755008982864412714) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 972886377069330480) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 864785690750451736) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698537163) (lf 981902372551442516) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 8707664920497642422284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997286160605188) (lf 3277175) (lf 891816085681651772) (lf 9887652997286160605188)) (node (lf 91882494649641645356941328) (lf 783712102706954268) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 103366625961301253300994070) (lf 129755191083116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 828760197903614002) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 864791194952532022) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780456) (lf 9297942734051098345516) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14765719712) (lf 127556167467056) (lf 14765719712) (lf 14765719712)) (node (lf 139105067245805) (lf 846767993437601828) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214797329) (lf 837765192095219728) (lf 2214797329) (lf 2214797329)) (node (lf 1564859) (lf 8855419035764380090414) (lf 1564859) (lf 1564859)) (node (lf 136904835915945) (lf 120959097602128) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293443) (lf 134148203872292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3342667) (lf 828760193340211250) (lf 1089541)) (node (lf 59926403915789) (lf 100061195714584) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137682628) (lf 9298239996915272777818) (lf 129757137682628) (lf 129757137682628)) (node (lf 132507124990184) (lf 8560172032700990390284) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892968591) (lf 3359103) (lf 972885277557784644) (lf 13892968591)) (node (lf 4094058533) (lf 9298023790048298139676) (lf 4094058533) (lf 4094058533)) (node (lf 5973401685) (lf 111063492804644) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 1044936278552674360) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478164998020038606860) (lf 85763786211344) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 102816351084699) (lf 8855301941074556616748) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 101161445752888) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131228) (lf 108856349163556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120685952419553314) (lf 102260219002896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151776) (lf 9150666024534118629430) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 1098999263142862940) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 8707745999584586399782) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 7305793459875714990136) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 1080977167783411736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813011087502) (lf 882810539720867852) (lf 113813011087502) (lf 113813011087502)) (node (lf 16309182643) (lf 101165002326052) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 13086916624) (lf 1062958370958999622) (lf 14161207443)) (node (lf 101717107957927) (lf 7600833269868454576168) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 860285396503117862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 972885281584382020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730829) (lf 783712100156669968) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 9150666019036560490540) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 107758515519556) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 101160438923300) (lf 2105583) (lf 2105583))) (node (node (lf 57727112241189) (lf 1117005965339246608) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839118407) (lf 8855365002464456196160) (lf 5839118407) (lf 5839118407)) (node (lf 110016824881924623630630956) (lf 828739301008506892) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309861) (lf 828755795293700138) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403029131) (lf 3309923) (lf 1098979471933440056) (lf 10403029131)) (node (lf 62125695688745) (lf 6346436651858344083484) (lf 62125695688745) (lf 62125695688745)) (node (lf 1089988771729391762) (lf 12819005488) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105316) (lf 801734202092830762) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 9002984000946279481426) (lf 5838921751)) (node (lf 66524279136281) (lf 9298023796645367906344) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810651) (lf 990885382885965866) (lf 1810651) (lf 1810651)) (node (lf 16846315707) (lf 134150351650896) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 981877083783626768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139100906021021) (lf 864786791604420654) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 990900775847247935) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 107757508788260) (lf 17249050873) (lf 17249050873))) (node (node (lf 90067113590792198824411146) (lf 1135043453861691408) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047159879) (lf 9298239982621621616704) (lf 7047159879) (lf 7047159879)) (node (lf 15906676909) (lf 6936741460621285212172) (lf 15906676909) (lf 15906676909)) (node (lf 3359031) (lf 846777889042399280) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 118753162035248) (lf 1335429)) (node (lf 59926403964965) (lf 1116987273641295896) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410416439435) (lf 1080983764853276756) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695761) (lf 828739302619283468) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95118293049477) (lf 3449251) (lf 972880879511273532) (lf 95118293049477)) (node (lf 7718002739) (lf 8855256896282189807644) (lf 7718002739) (lf 7718002739)) (node (lf 119311441748167) (lf 134150351650911) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122665) (lf 97866467639346) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550643867) (lf 1080969474624847936) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 7896026213243641315372) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 882810542271004722) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 846770192460890148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319069) (lf 981880382318559248) (lf 1319069) (lf 1319069)) (node (lf 35738222010417) (lf 9298276001523035996206) (lf 35738222010417) (lf 35738222010417)) (node (lf 136905372803241) (lf 129749620613200) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 1062970465587003428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3490127) (lf 8707709977384637136946) (lf 1155205)) (node (lf 130303739125901) (lf 864793387331960856) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970471896088716) (lf 105015709261880) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1990771) (lf 8560181039900245147660) (lf 1990771) (lf 1990771))) (node (node (lf 10035244966473436872716) (lf 3473791) (lf 7969939303522319876164) (lf 10035244966473436872716)) (node (lf 7852236857) (lf 8855364982673246896156) (lf 7852236857) (lf 7852236857)) (node (lf 5973401625) (lf 115455096930340) (lf 5973401625) (lf 5973401625)) (node (lf 136905775325369) (lf 891816090245054524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572230805) (lf 100059182202896) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 8043708252224643252268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 882810542942093372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 127550328537124) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005338443943) (lf 1135009369000722448) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 9150449853951027707962) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 81373255991308) (lf 15906726059) (lf 15906726059)) (node (lf 3440925) (lf 1062940778772955174) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11275387012) (lf 3539287) (lf 8560172056890246201400) (lf 11275387012)) (node (lf 131403384971407) (lf 131948912214040) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465169) (lf 909832137485139980) (lf 5436465169) (lf 5436465169)) (node (lf 8389566579) (lf 9932767268) (lf 8389566579) (lf 8389566579))) (node (node (lf 7748434236364146507923) (lf 136352529055760) (lf 8707836089169320017990) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 9297933724652820332584) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 909832139229970470) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854496202495295672) (lf 1098986071150985284) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8117414157133615939724) (lf 927827290380009488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 7084369475098456277038) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676933) (lf 1044942878508122180) (lf 15906676933) (lf 15906676933)) (node (lf 2056383) (lf 1098979471933243428) (lf 2056383) (lf 2056383))) (node (node (lf 31339370061861) (lf 131948912214032) (lf 31339370061861) (lf 31339370061861)) (node (lf 127008023109831) (lf 981890277923520576) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314358828) (lf 76971182948364) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227943) (lf 7305757423382114566186) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624270987) (lf 3309929) (lf 8117540271112959230008) (lf 13624270987)) (node (lf 35737416605737) (lf 6862963500321660567580) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369477) (lf 107764958527556) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 97866467393584) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 864785697394393132) (lf 9003074085033454960744) (lf 14429642887)) (node (lf 3825541145) (lf 8855419032465845207080) (lf 3825541145) (lf 3825541145)) (node (lf 14832853149) (lf 105015708942384) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 1098993767732379730) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564833) (lf 783720896249823248) (lf 1564833) (lf 1564833)) (node (lf 139100905906333) (lf 9150449847353957941294) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503777959) (lf 1062958370959122502) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 1098986069003108388) (lf 17249018097) (lf 17249018097))) (node (node (lf 96218878664843) (lf 85767544340504) (lf 96218878664843) (lf 96218878664843)) (node (lf 7047159889) (lf 1080977167783460942) (lf 7047159889) (lf 7047159889)) (node (lf 7584211023) (lf 7969759128750899150860) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 972878680487821360) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1044953867785797680) (lf 1335431)) (node (lf 33538393350181) (lf 864786790262095896) (lf 33538393350181) (lf 33538393350181)) (node (lf 13624713357) (lf 1135039055815114836) (lf 13624713357) (lf 13624713357)) (node (lf 62129454063665) (lf 7231970430594467725324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774704907278172292) (lf 3187075) (lf 8560262131081817030716) (lf 774704907278172292)) (node (lf 837769598262853778) (lf 8855274910680699322396) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211661586583) (lf 105015306240036) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 1062947378527305778) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 1116999922857476160) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9297978762848117375020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 97862910869554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719037) (lf 972870983906312228) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 352291) (lf 837769590141796368) (lf 352291) (lf 352291)) (node (lf 96718788228421268288176160) (lf 8855301946572114755638) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117020816129425576) (lf 990907373118521426) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440913) (lf 7231889380094826070054) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 9002902918560800620594) (lf 13221601413)) (node (lf 129753983303820) (lf 105558753935384) (lf 129753983303820) (lf 129753983303820)) (node (lf 100949364644900102929465414) (lf 105013293711372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 1098955282677628940) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 89620666875920) (lf 8560262135479863541828) (lf 1204243)) (node (lf 11363716799950966112292) (lf 1116978477548601372) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 66526426865689) (lf 120952655151140) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641238745) (lf 972880883537870908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88521223348365) (lf 5637341200) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575931) (lf 1080958476085788716) (lf 4362575931) (lf 4362575931)) (node (lf 7047258181) (lf 1044940129527726140) (lf 7047258181) (lf 7047258181)) (node (lf 1056863) (lf 846774590507466788) (lf 1056863) (lf 1056863))) (node (node (lf 6715398561535624495238) (lf 981890277923356688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 1116994970223018042) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 828743704692326412) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 9003056034351061729318) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1376390) (lf 3539291) (lf 8560181064089500958776) (lf 1376390)) (node (lf 1071961176664227982) (lf 1080981565829988376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 972854491702034444) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 127553281785892) (lf 8389566549) (lf 8389566549))) (node (node (lf 10000416900) (lf 107215269134360) (lf 9003056051943247773766) (lf 10000416900)) (node (lf 9076653869361651826838) (lf 783718699776720936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1098969576328650790) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 1044943975134068806) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 1116978477548142608) (lf 270359) (lf 270359)) (node (lf 8389107757) (lf 9150404811357684154414) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 1098986074036666436) (lf 7047274567) (lf 7047274567)) (node (lf 1153058960071049406) (lf 103359462211620) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12416524455) (lf 1080981565829988368) (lf 12416524455) (lf 12416524455)) (node (lf 1035941177349128326) (lf 8043744292016778559552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726061) (lf 1062926485121433612) (lf 15906726061) (lf 15906726061)) (node (lf 3359023) (lf 7305793452179133595690) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7453250302387237781643) (lf 3342701) (lf 8707908139066776682552) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 7895981168451274506268) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135158341) (lf 9932890192) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 108861583835184) (lf 16712130803) (lf 16712130803))) (node (node (lf 1261056276323049494) (lf 1080958479508570156) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 66524816023593) (lf 6715398563727063498796) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 108864469516336) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 1098997066267263064) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237135) (lf 927836086473162768) (lf 1237135) (lf 1237135)) (node (lf 9298023808194401632412) (lf 9150512897748741242926) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121032805) (lf 945866978798223434) (lf 8121032805) (lf 8121032805)) (node (lf 17248952513) (lf 1044943972181000228) (lf 17248952513) (lf 17248952513))) (node (node (lf 6862972516324592599178) (lf 864783491727163416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 828739301008605196) (lf 16175194343) (lf 16175194343)) (node (lf 3473723) (lf 1062952873400696880) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 1044942872669356080) (lf 548869)) (node (lf 1417261) (lf 783720896249823256) (lf 1417261) (lf 1417261)) (node (lf 12175328513094792527882) (lf 9150666037728258162766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 1062926485121531916) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 7969876248729490063420) (lf 9887652990688889487364)) (node (lf 62126769446929) (lf 6715398554930970476572) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632900) (lf 120959098060892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 127553281785904) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 981880387217866798) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 7895990184446622285868) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832836769) (lf 6375997488) (lf 14832836769) (lf 14832836769)) (node (lf 114852675792889672121417788) (lf 1099008061383540844) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830105) (lf 1116987273641295888) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 1116988373153251374) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820840) (lf 115461539381328) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3219847) (lf 120952453726244) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1062977062656868400) (lf 1335443)) (node (lf 59926672416781) (lf 1116988373152940056) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832672909) (lf 9298239994716249522262) (lf 14832672909) (lf 14832672909)) (node (lf 141303419347177) (lf 8707709956493916209164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706443) (lf 3441021) (lf 8560181070686570725444) (lf 13892706443)) (node (lf 4094107699) (lf 7896071240443822080028) (lf 4094107699) (lf 4094107699)) (node (lf 1108004270018969750) (lf 107758515421220) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643749955258445145505848) (lf 101165002522680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164982626875817996) (lf 1080983764853276707) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138001394393267) (lf 7600923344060025405484) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 891817741928415288) (lf 1876131) (lf 1876131)) (node (lf 139104664527037) (lf 101158828245028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274378863047984037892) (lf 1116992771199516688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194305118368) (lf 1116992771199762486) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255283307) (lf 1062968266563772504) (lf 8255283307) (lf 8255283307)) (node (lf 3408153) (lf 882796791798988838) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1237127) (lf 3490133) (lf 7969840217733447778360) (lf 1237127)) (node (lf 26941189349415) (lf 113255335444504) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717199) (lf 105012756086796) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 93468420816932) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 107213926793232) (lf 9003056050843736145988) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 134153237332004) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956054201) (lf 891820488291565636) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914386137229) (lf 138546786795536) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 8855419034664868462636) (lf 4094124061) (lf 4094124061)) (node (lf 7852564549) (lf 909834889686761540) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 846777889042399268) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1384489) (lf 963883575726948368) (lf 1384489) (lf 1384489)) (node (lf 15369543813) (lf 927847081992372288) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930661) (lf 1098959682335047692) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195173) (lf 972870983906361386) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5033385995) (lf 3514795) (lf 972878680488017976) (lf 5033385995)) (node (lf 62125695688749) (lf 1117024657037197336) (lf 62125695688749) (lf 62125695688749)) (node (lf 133605092909203) (lf 12819005476) (lf 133605092909203) (lf 133605092909203)) (node (lf 138555110105330) (lf 1062940781457539110) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5838675991) (lf 774708756574732316) (lf 1099005860212703312) (lf 5838675991)) (node (lf 8120639543) (lf 864783493069537320) (lf 8120639543) (lf 8120639543)) (node (lf 1567320846287716436) (lf 891817740988891178) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599003) (lf 120956211920976) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 927833887449874448) (lf 778267) (lf 778267)) (node (lf 139101174472891) (lf 9150422825756193669166) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577798375) (lf 108858027147334) (lf 16577798375) (lf 16577798375)) (node (lf 8658034801) (lf 1062952873400696868) (lf 8658034801) (lf 8658034801))) (node (node (lf 1400875) (lf 1135026961187029008) (lf 1400875) (lf 1400875)) (node (lf 7047012421) (lf 9150566950839874437184) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091565) (lf 8707610877302113878028) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391797) (lf 1044928579018293290) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 990900775847247920) (lf 1106053)) (node (lf 59926672416811) (lf 927836086473162776) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 1080981565829988436) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 6936804511016068513804) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049483) (lf 3375481) (lf 7969885255928744820796) (lf 95118293049483)) (node (lf 1466419) (lf 8855220867485170778140) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 129752305074271) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 846774596413128754) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 981884785264377910) (lf 6107389979) (lf 6107389979)) (node (lf 136352328261814) (lf 7084369473998944649260) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752254075040) (lf 129755190755376) (lf 140752254075040) (lf 140752254075040)) (node (lf 139105067245789) (lf 1044926379994693668) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346521) (lf 864786790262095888) (lf 4362346521) (lf 4362346521)) (node (lf 1564855) (lf 9150566940944269787182) (lf 1564855) (lf 1564855)) (node (lf 136905372803301) (lf 120952655151184) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 1044953867785797668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 7969822200036403380274) (lf 2483134469)) (node (lf 59927477723149) (lf 981884780365135896) (lf 59927477723149) (lf 59927477723149)) (node (lf 120959836651660) (lf 9298276025712291807322) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541484) (lf 8707745985290935238668) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 927837190347636870) (lf 3383707) (lf 1044942872669454404) (lf 927837190347636870)) (node (lf 7852236851) (lf 927827290783072284) (lf 7852236851) (lf 7852236851)) (node (lf 66526426882133) (lf 12818448420) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554745) (lf 1062950677062189112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478164998020239958028) (lf 92361661284368) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138001260109995) (lf 9150449846254446313516) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 972882535221231672) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131196) (lf 5369102372) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 981886979388424208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231119008) (lf 9298239977124063477814) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 1062977062656868447) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 9002893904764476096550) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 882806687403638840) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 1135020364117164056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130855776895118) (lf 882782499154460684) (lf 130855776895118) (lf 130855776895118)) (node (lf 9224480056519836713138) (lf 103364025614372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 131952334995472) (lf 1098987168514834502) (lf 12013756563)) (node (lf 101717107957911) (lf 774711500521963560) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 860288695038050342) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 990899680093896772) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6936696433977169445004) (lf 819740897712504848) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362575917) (lf 9298239971626505338924) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 945863680263340100) (lf 16443580645) (lf 16443580645)) (node (lf 2105535) (lf 972878680487821348) (lf 2105535) (lf 2105535))) (node (node (lf 31339370061863) (lf 1135020364117164048) (lf 31339370061863) (lf 31339370061863)) (node (lf 6912860231) (lf 9150512907644345892928) (lf 6912860231) (lf 6912860231)) (node (lf 13429734148749317144620) (lf 846753699786424332) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326245) (lf 7969822195638356869162) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11476770955) (lf 3342691) (lf 7969939296925250109496) (lf 11476770955)) (node (lf 35737416622097) (lf 9150341751067296202780) (lf 35737416622097) (lf 35737416622097)) (node (lf 1089990970752647314) (lf 105015307042866) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 846770198366617642) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 878297596391964716) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 4362543145) (lf 8855364989270316662824) (lf 4362543145) (lf 4362543145)) (node (lf 16980353243) (lf 1044928579018416170) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 972892978165776466) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 1080956277062172688) (lf 1319067) (lf 1319067)) (node (lf 106115557073053) (lf 7896071250339426730030) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040911015) (lf 990900776048754758) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 972885277557686308) (lf 17249050865) (lf 17249050865))) (node (node (lf 90068884478223274941366282) (lf 774704900767711256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973352517) (lf 9298276011418640646208) (lf 5973352517) (lf 5973352517)) (node (lf 16980484269) (lf 7231889365801174908940) (lf 16980484269) (lf 16980484269)) (node (lf 3408183) (lf 882806686598234160) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 127550328799280) (lf 1597573)) (node (lf 33538124898317) (lf 1135001672419213336) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058124478159274122) (lf 1117012562409111636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695729) (lf 7969822179145682452492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246853) (lf 3473785) (lf 1044938474622943292) (lf 10537246853)) (node (lf 102816619585683) (lf 9150404801462079504412) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 105014500835364) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 945853788215459890) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 1080969471201927232) (lf 14698127515) (lf 14698127515)) (node (lf 33539064487979) (lf 8043600165833586163756) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 882803389875388466) (lf 876645) (lf 876645)) (node (lf 139105067049149) (lf 882798990016725028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1581217) (lf 1080959575597105168) (lf 1581217) (lf 1581217)) (node (lf 96716463925156082222497824) (lf 7600923349557583544374) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1117024664621465828) (lf 134153237332048) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 1062977062656868388) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3539279) (lf 9002857882564526833714) (lf 1220741)) (node (lf 130304812884109) (lf 102260219002904) (lf 130304812884109) (lf 130304812884109)) (node (lf 129757137633420) (lf 107764958093380) (lf 129757137633420) (lf 129757137633420)) (node (lf 8255348851) (lf 8707754992490189996044) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035389081661512728588) (lf 3539327) (lf 8117513256112264724548) (lf 10035389081661512728588)) (node (lf 7852204069) (lf 9150512887853136592924) (lf 7852204069) (lf 7852204069)) (node (lf 66526426882073) (lf 118760074313764) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283625) (lf 909830488754569276) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914386186381) (lf 102258473893904) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 8855364991469339918380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 909832140706365500) (lf 1876069) (lf 1876069)) (node (lf 9445872510601273245884) (lf 129749620228132) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100616656707719) (lf 927847081589604368) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 9298023806540972556346) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 765693309909024780) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 1098969576328790054) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1097860) (lf 3359067) (lf 9002893914660080746552) (lf 1097860)) (node (lf 855780147877691534) (lf 136347495596056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434513) (lf 105012756348940) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 115458653700132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771907383428) (lf 138549404860432) (lf 8560280150977884684358) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 6715398561528040243240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 91265841102886) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056315) (lf 108861583917126) (lf 2056315) (lf 2056315))) (node (node (lf 8117414155484147122316) (lf 85767544340496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 7600878309163263246382) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 1044942872669577284) (lf 16443547845) (lf 16443547845)) (node (lf 2023663) (lf 882808885621522468) (lf 2023663) (lf 2023663))) (node (node (lf 57727649128485) (lf 136347495596048) (lf 57727649128485) (lf 57727649128485)) (node (lf 118211393151111) (lf 1080969471202066496) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 972854491231846412) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162411) (lf 846770193803214890) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11476885643) (lf 3342697) (lf 8560262128882793775160) (lf 11476885643)) (node (lf 26941055115281) (lf 7084324429206577840156) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327403610195) (lf 107762072412228) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986798647) (lf 101165002326064) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 878307491996762156) (lf 14429905047) (lf 14429905047)) (node (lf 8120639529) (lf 9150666016837537234984) (lf 8120639529) (lf 8120639529)) (node (lf 2072797) (lf 105015977410608) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 990910675210174552) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 819749693805658128) (lf 1269911) (lf 1269911)) (node (lf 864795044787617948) (lf 9298023799943902789678) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870068535266164902) (lf 1098987168514957382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2105593) (lf 108857020432420) (lf 2105593) (lf 2105593))) (node (node (lf 129204361732267) (lf 1080949679992307736) (lf 129204361732267) (lf 129204361732267)) (node (lf 1477237858288320580) (lf 1117005965339295822) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 7584210991) (lf 8560054939110678544396) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 1044936275599491120) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1062968266563715120) (lf 1597575)) (node (lf 26941055082509) (lf 927837185984806936) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611403) (lf 1135043453861691476) (lf 15906611403) (lf 15906611403)) (node (lf 111225898279995991999184976) (lf 7305757406889440149516) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3154255887) (lf 3219847) (lf 9003002003250161090620) (lf 3154255887)) (node (lf 1089973376620322978) (lf 9150422815860589019164) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164759) (lf 105015708942372) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943320) (lf 1098976175546335282) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8043618171440365453450) (lf 963883580894396494) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 7084387488397454164012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1044940128856637490) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 1044928579017981988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 864791188308672528) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268019740704) (lf 9150449851752004452406) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664621465768) (lf 1044950569250971730) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457297) (lf 828753594659766310) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 1098976173398556722) (lf 13221666949)) (node (lf 1062952877763674252) (lf 963875879145439256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 81373256474636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 8707836057283482812428) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 107212852920336) (lf 8707836088069808390212) (lf 3422773267)) (node (lf 1387172460931514418) (lf 1134992876326518812) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 8120901657) (lf 127556167467044) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238713) (lf 990895282047385660) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914654638229) (lf 117653515730960) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026797) (lf 1116987273641623596) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258149) (lf 1044938474623066172) (lf 7047258149) (lf 7047258149)) (node (lf 1007735) (lf 882803388063301668) (lf 1007735) (lf 1007735))) (node (node (lf 8486322024707362447522) (lf 1080969471201902608) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728707) (lf 1135009369000935482) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 846758103201841164) (lf 15772246187) (lf 15772246187)) (node (lf 3440927) (lf 9003074048749571244070) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1376388) (lf 3178845) (lf 8707755016679445807160) (lf 1376388)) (node (lf 8781505959233624260750) (lf 1117010363385823256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 990868890211549196) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 129752305074212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771907383428) (lf 113260637044760) (lf 9003074066341757288518) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 8855220874082240544808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 1098983323579875366) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 1062958373643583558) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 1134992876326060048) (lf 270351) (lf 270351)) (node (lf 8389107741) (lf 9297978763947629002798) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 1098986069003329604) (lf 7047274535) (lf 7047274535)) (node (lf 2105473) (lf 945859281344233508) (lf 2105473) (lf 2105473))) (node (node (lf 128105521160359) (lf 1117010363385823248) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 8855401031261475225664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091621) (lf 1098955282677268492) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408175) (lf 7453367404769078444074) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1155085) (lf 3285391) (lf 9003056044246666379320) (lf 1155085)) (node (lf 62125695672337) (lf 8043555121041219354652) (lf 62125695672337) (lf 62125695672337)) (node (lf 51133264076869) (lf 115461539922002) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 9932767280) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028833030774806) (lf 1080958476085649452) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 66524816023577) (lf 6862972516317008347180) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 108858027065392) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 1062970468271489116) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564823) (lf 94563637493776) (lf 1564823) (lf 1564823)) (node (lf 1135011022429847708) (lf 9298086850338686091310) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 8121098345) (lf 972888576562495562) (lf 8121098345) (lf 8121098345)) (node (lf 2105537) (lf 1062958370958917668) (lf 2105537) (lf 2105537))) (node (node (lf 8633913991695816810658) (lf 92364614205464) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 58829979639883) (lf 9298122896727891165262) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 846753699786522636) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 1098981670956531760) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 1098986069003108400) (lf 90119)) (node (lf 26941055131685) (lf 819749693805658136) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328519691862294538) (lf 9298239990318203011150) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 1098955282677366796) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605194) (lf 3539313) (lf 8560172059089269456956) (lf 9887652997286160605194)) (node (lf 91882494649641645491191848) (lf 6862972507520915324956) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544308438262711230546) (lf 127556167827560) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577781975) (lf 129752305074224) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378259) (lf 1116988376039227438) (lf 1946378259) (lf 1946378259)) (node (lf 136902151184553) (lf 8855220876281263800364) (lf 136902151184553) (lf 136902151184553)) (node (lf 17248788641) (lf 120959097602096) (lf 17248788641) (lf 17248788641)) (node (lf 114852565098911132447113276) (lf 91262686642212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214830097) (lf 1135001672419213328) (lf 2214830097) (lf 2214830097)) (node (lf 516143) (lf 1135002771931168814) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 115455096930384) (lf 136905372803303) (lf 136905372803303)) (node (lf 3252619) (lf 127550328799268) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3260747) (lf 1099005860212703280) (lf 1597587)) (node (lf 33538124849165) (lf 1135002771930857496) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906414733) (lf 9298276023513268551766) (lf 15906414733) (lf 15906414733)) (node (lf 1153054011731837160) (lf 7453367388276404027404) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 3506557) (lf 9002902928456405270596) (lf 11745222791)) (node (lf 3825623077) (lf 8855301932278463594524) (lf 3825623077) (lf 3825623077)) (node (lf 1108003719927611542) (lf 108864469516324) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955257345633878072) (lf 945857086750343224) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478164998020239958042) (lf 1080983764853276739) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399583387) (lf 864785692092792876) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 891813887665029176) (lf 1925351) (lf 1925351)) (node (lf 139104664395965) (lf 103358119936036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368103) (lf 1135007169977434128) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 8855401025763917086774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 1044956066809110620) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 7969876236634862157862) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1368199) (lf 3539285) (lf 8560136028093227171896) (lf 1368199)) (node (lf 26941189316623) (lf 963883575726948376) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 860285394758287372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 9932505124) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 105564055535632) (lf 972886377069412422) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 6420241649148895789096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 134148203995172) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136904835801273) (lf 107762072289348) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572181645) (lf 756690501989793808) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107771) (lf 9150566939844758159404) (lf 8389107771) (lf 8389107771)) (node (lf 7852564517) (lf 909834883244310596) (lf 7852564517) (lf 7852564517)) (node (lf 2105595) (lf 882806686598234148) (lf 2105595) (lf 2105595))) (node (node (lf 26940786663461) (lf 981897974504865808) (lf 26940786663461) (lf 26940786663461)) (node (lf 125357547602052) (lf 7896134310629814681664) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930605) (lf 765688905285795852) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227941) (lf 1062942977795948586) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033517067) (lf 3162467) (lf 1044936275599687736) (lf 5033517067)) (node (lf 35737416622121) (lf 1135039055815114776) (lf 35737416622121) (lf 35737416622121)) (node (lf 1089990970954113218) (lf 105014501736486) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136355885498596) (lf 1098969578476568614) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3691175955) (lf 878296495806578716) (lf 1099008059235991632) (lf 3691175955)) (node (lf 35737953558553) (lf 8855301938875533361192) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567303803656110108) (lf 105014769614890) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980598971) (lf 127553281785936) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 92364614205456) (lf 188431) (lf 188431)) (node (lf 103916399599773) (lf 9297996778346138517550) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638257863) (lf 945864779774967878) (lf 15638257863) (lf 15638257863)) (node (lf 8658034753) (lf 1098981670956531748) (lf 8658034753) (lf 8658034753))) (node (node (lf 32438747504683) (lf 1117024657037197328) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973352519) (lf 9298140903429819285568) (lf 5973352519) (lf 5973352519)) (node (lf 16175177901) (lf 765688905688498188) (lf 16175177901) (lf 16175177901)) (node (lf 3424565) (lf 8707908131370195288106) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1044943972181000240) (lf 1138821)) (node (lf 33538124898341) (lf 94563637493784) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 1117010363385823316) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946225) (lf 7231952416195958210572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537246859) (lf 3408249) (lf 8560181066288524214332) (lf 10537246859)) (node (lf 3959873587) (lf 9150368772665060474908) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 134150351650879) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 882803393432158258) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 981890282822516800) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475176) (lf 7600878308063751618604) (lf 136351858475176) (lf 136351858475176)) (node (lf 17181671584) (lf 129749620613168) (lf 17181671584) (lf 17181671584)) (node (lf 139105067245757) (lf 93461709930532) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4362346513) (lf 95663149137936) (lf 4362346513) (lf 4362346513)) (node (lf 1564847) (lf 9150666020136072118318) (lf 1564847) (lf 1564847)) (node (lf 132506789388457) (lf 127550328922192) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178765) (lf 1062968266563715108) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 9002839868166017318962) (lf 4630618117)) (node (lf 103915460059277) (lf 1080963973643681816) (lf 103915460059277) (lf 103915460059277)) (node (lf 129755929673868) (lf 9298276037806919712880) (lf 129755929673868) (lf 129755929673868)) (node (lf 140753663541480) (lf 891789697402585100) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 26939175854093) (lf 3408255) (lf 1062957271447371844) (lf 26939175854093)) (node (lf 7852154917) (lf 7896134290838605381660) (lf 7852154917) (lf 7852154917)) (node (lf 48934106603545) (lf 6375997476) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775456473) (lf 1098979474081218616) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86322065875085) (lf 94560952975376) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 9298023798844391161900) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 1044940129259290680) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345000124) (lf 118753161773092) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059377319) (lf 1080966172666970128) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 864793388674187322) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 1099005860212703327) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 891803991053746214) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 7748515317645549535288) (lf 13355901063)) (node (lf 96218744414351) (lf 117653516222488) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855776862350) (lf 891817738975625228) (lf 130855776862350) (lf 130855776862350)) (node (lf 2007157) (lf 107762072191012) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 131954482479120) (lf 8117540278809540624454) (lf 14161240211)) (node (lf 135802102669491) (lf 8855211866882985787432) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 860290894061338662) (lf 138003542139091) (lf 138003542139091)) (node (lf 9187586568371679461560) (lf 1044942875622441028) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8117288054694580748428) (lf 837755296490422288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362575901) (lf 9298276000423524368428) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 972885278027612228) (lf 15638241477) (lf 15638241477)) (node (lf 2056439) (lf 1044936275599491108) (lf 2056439) (lf 2056439))) (node (node (lf 57727649128487) (lf 117653516222480) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302181895) (lf 9298086860234290741312) (lf 5302181895) (lf 5302181895)) (node (lf 13429788193594314407980) (lf 882782497342259212) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162407) (lf 8560118005998136262698) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624254603) (lf 3211625) (lf 8560235107285029503032) (lf 13624254603)) (node (lf 62126769446959) (lf 6420241642551826022428) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 105015709696056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 1062942980480794666) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642899) (lf 819749701120606252) (lf 9003002018643323879512) (lf 14429642899)) (node (lf 4362543129) (lf 1116985074618368040) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 1062954526829281322) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 990907376675291218) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 1116985074618007568) (lf 1319063) (lf 1319063)) (node (lf 139101174472877) (lf 8043645202929371578414) (lf 139101174472877) (lf 139101174472877)) (node (lf 16577781959) (lf 1044943972181205062) (lf 16577781959) (lf 16577781959)) (node (lf 2105597) (lf 1044942872669356068) (lf 2105597) (lf 2105597))) (node (node (lf 90068884532266470469812234) (lf 783712100156669976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7047094341) (lf 963883575726997582) (lf 7047094341) (lf 7047094341)) (node (lf 9298240007368016167084) (lf 7305676342096147333132) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424567) (lf 891813885987192880) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 129749620490288) (lf 1138823)) (node (lf 59927477723179) (lf 819750793317302296) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832722117) (lf 1135026961187029076) (lf 14832722117) (lf 14832722117)) (node (lf 70926084186161) (lf 8560117989505461846028) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11610988677) (lf 3506553) (lf 1062952873400860732) (lf 11610988677)) (node (lf 133603213631667) (lf 7084387479601361141788) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 105014769303588) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 972875385979732018) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 1080971125838446656) (lf 12550627475) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 8855256905078282829868) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876647) (lf 891817741525762098) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 891806189405683748) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 1116988373152940048) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241712) (lf 864791189650931766) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9150666052579048063144) (lf 134148203995216) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375377) (lf 1099005860212703268) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1613957) (lf 3293521) (lf 882803388868755506) (lf 1613957)) (node (lf 103365704237196) (lf 1080966172666970136) (lf 103365704237196) (lf 103365704237196)) (node (lf 1695823) (lf 118760074371160) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 1044912086343876620) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072140) (lf 2349006864) (lf 9002956971651933814852) (lf 82209907429036952849072140)) (node (lf 7852236837) (lf 981870486714220572) (lf 7852236837) (lf 7852236837)) (node (lf 8120901717) (lf 118753631862820) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283609) (lf 103364025778236) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506572230797) (lf 105557411430416) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 9150512896649229615148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 105015977574460) (lf 7315726437) (lf 7315726437)) (node (lf 1056891) (lf 134148203610148) (lf 1056891) (lf 1056891))) (node (node (lf 127005875314855) (lf 105558753935376) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 927843783457488954) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 81373256089612) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 8560262118987189125158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11275387012) (lf 3473755) (lf 891813886658396216) (lf 11275387012)) (node (lf 1071961176664260774) (lf 138546787287064) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965201) (lf 76972189941772) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 118757188632612) (lf 8389599349) (lf 8389599349))) (node (node (lf 85771907383428) (lf 138551552344080) (lf 9003002008747719229510) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 6862972514117985091624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241050) (lf 1044940128051331110) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8389615731) (lf 972886381096009798) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615890572) (lf 981870486713761808) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 819750795330633774) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008067021611204) (lf 1062957277017636932) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2023615) (lf 891816085010481188) (lf 2023615) (lf 2023615))) (node (node (lf 57728185999397) (lf 138546787287056) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575865442498) (lf 1116998268757901376) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177963) (lf 990868890009763852) (lf 16175177963) (lf 16175177963)) (node (lf 3195179) (lf 8560136020396645777450) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624369291) (lf 3178861) (lf 8707836081472738623544) (lf 13624369291)) (node (lf 62125695672361) (lf 7600833263271384809500) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995625029) (lf 108861584040006) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 103364025614384) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 963877534184423468) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639513) (lf 9298239969427482083368) (lf 8120639513) (lf 8120639513)) (node (lf 1810589) (lf 107764957872176) (lf 1810589) (lf 1810589)) (node (lf 68727732084845) (lf 1044953870738718808) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269903) (lf 837764092583575568) (lf 1269903) (lf 1269903)) (node (lf 1135012671898730668) (lf 927837186387722286) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1908841) (lf 111063492853834) (lf 1908841) (lf 1908841)) (node (lf 17249018049) (lf 972886377069330468) (lf 17249018049) (lf 17249018049))) (node (node (lf 129205167038635) (lf 1116978477548142616) (lf 129205167038635) (lf 129205167038635)) (node (lf 1477237858288402502) (lf 8043744299713359953998) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 7449731119) (lf 8707628891700623392780) (lf 7449731119) (lf 7449731119)) (node (lf 3391803) (lf 103359462211632) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1098997064119550000) (lf 1204363)) (node (lf 59926672416805) (lf 95663149137944) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832722061) (lf 8855419057754612645974) (lf 14832722061) (lf 14832722061)) (node (lf 111225898279995991998988336) (lf 7453331359479384997900) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301739535) (lf 3375485) (lf 8707908141265799938108) (lf 5301739535)) (node (lf 1089971177395601554) (lf 9297996768450533867548) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108004270019068102) (lf 101161445556260) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643749955258445950943288) (lf 846777894948012088) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 119857706909780) (lf 1286173) (lf 1286173)) (node (lf 94905178124557991190806554) (lf 8855274919476792344620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925349) (lf 1044932977064927282) (lf 1925349) (lf 1925349)) (node (lf 141304224653501) (lf 1062942977795899428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1400995) (lf 100061195714576) (lf 1400995) (lf 1400995)) (node (lf 106115557171361) (lf 9298023804341949300790) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664621449384) (lf 1062964968028889170) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490065) (lf 1044926379994775590) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3342675) (lf 9003056040948131495986) (lf 1105927)) (node (lf 1062952877763674252) (lf 1080969471201902616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 105012755988492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 8707854071681992327180) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 92369915805712) (lf 9002983993249698086980) (lf 5570453523)) (node (lf 1387172460931514404) (lf 8043744272225569259548) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 16711885015) (lf 127550328922148) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 1044938477575929916) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121506840682645) (lf 119852807421968) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 1135001672419541036) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 1062954528037240892) (lf 7852630117) (lf 7852630117)) (node (lf 1007711) (lf 97861903990820) (lf 1007711) (lf 1007711))) (node (node (lf 8486285992611741450374) (lf 1116998268757737488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 882786900220870668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 828755793683021866) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1138699) (lf 3244381) (lf 9002902921859335503928) (lf 1138699)) (node (lf 26941189365801) (lf 1135024762163740696) (lf 26941189365801) (lf 26941189365801)) (node (lf 102158438020456222141603906) (lf 1044940126306500620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 134150351650852) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10470203524) (lf 119857706909720) (lf 8560280153176907939914) (lf 10470203524)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 105014769352746) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 1098987170662613062) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 774711497837576208) (lf 778273) (lf 778273)) (node (lf 68723570745373) (lf 7084387489496965791790) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986798631) (lf 909835989198389318) (lf 7986798631) (lf 7986798631)) (node (lf 8658067577) (lf 972880879511109668) (lf 8658067577) (lf 8658067577))) (node (node (lf 15637749927) (lf 1135024762163740688) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 9150548936441364922432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 6936723446222775697420) (lf 16175177957) (lf 16175177957)) (node (lf 3457327) (lf 8707746001783609655338) (lf 3457327) (lf 3457327)))) (node (node (node (lf 15944059559941) (lf 3441009) (lf 9003074058645175894072) (lf 15944059559941)) (node (lf 35737416572945) (lf 8855211860285916020764) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672078421) (lf 115458653806674) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 115458653700144) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261056277933662230) (lf 1080971124496269356) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 66524279021593) (lf 7084333445201925619756) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 111063492804656) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 1098999265290518620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564815) (lf 963864884028997648) (lf 1564815) (lf 1564815)) (node (lf 1135012671898615964) (lf 963865983540953134) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 66528037642281) (lf 1044946171204460618) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162371) (lf 1098987168514752548) (lf 3162371) (lf 3162371))) (node (node (lf 8633859947400709554314) (lf 1080956277062172696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033081278475) (lf 8855419053356566134862) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 76971183046668) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 891820483057057840) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p30630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c0a951938b7a01e410051918ebe195c381425b871e096a1d2c38903220e9210bc2171bee37ac1068e249bef43dc1048df6842f379c6fe82171c0907ae0cd806103d5463e12b918d8c0e180c29941ef833601840f7518b968e2b0404189e2875b1df41d651898e9e1d1c36851878ec21c0a8c2c02f230715041e1481590c620528c0c7270cc945fe0c9874722fb13dc28743a987121df40ca83a8a2f71df428751798efa06541d551778bea0e1c138809d049145d61b88771075545ce3b18398a24f14fc89351718a963dc28b7cf290c323daa8b6d1630ed61d6a361c77d22cd1ac635886c30eb545ae03381eca2d309ac140898ca2cf065428842c7870a0b1a8b2c3b9009a02ac1ef47db915a1f6a3d8c8a30f61458e37186e10a6545862da860a837f06740df515f87120eb28a4c163016d1cd60558734a28f1b7c086831aa08b0e2c377902d8bf21d6a433c38b0de21d6a411c19507591f5632580d1053d055e31d85330cfa199a0aac15502da055a209c5ff0c59008601090750a9e41442a6854b20ee104c70a8f4d20f20adc1578ea9208a40b4369c0c50072051406e46cf8da61d24367478790f21f1a08cc849115a1e8a010c02120ee154c8288119104500860108f4c85a3148c28e83da8043170441187870aee155c16880208f03146c43b889b10cd0b462d39146804315dc2e087870aae208c8a4907920c201bc70a802d00421f543c087c305a20abc81640219046418403c8fcd0b5215dc2e087870aae45240cb805f03de0c4c010515d8c2a17328adc22b22b3184c8abc5a70b99208e41180351d51208e7a688230f0e41e4292852300520abc75480c5205945562d482190b99454e1938180a29f1f3c43b4879911221e2696c1410135208e024905907d241923c6c11f01ad1e1e2aa905107de4192168c54f20ea14d429285230a4214746968f3b1d5207140e582b7007a03147d082a1053e411402382d1037e0c8c01480a3030204f406a44139e9a08ac2e0802d20f2065c29a85250a420ebc1df8557082640b475482b7018a0a84822831306423f3403085a903de1f543c0880f10ee0f0c32d85d0882715347a682af20f1069634580f505b1046608c906100f201bc7e68e15034a08447a641a58232418420988150f1a1f2c29a81a48233454c1d785350a3a017c01180170232203c40887810f0e208c4338879229e41d42a5854d1e9a41dc83c81972292169c2e884050ca610dc28d83db079a41628a7d1530232203c3c08823075e147402f8023002e0f9482c83db086e10142d58fcd00da38547a6914f043a3fca8a7c535229d454e0188f4ca0e70fbc83a4119875e14d428e805f0046005c08c90790aa2153483b90751e9a169c1f2914920b20f6c21b840510461e043e188771e7616042e64119875e14d41e1848308f63aa4839906d023241641f090648233008c290801f08da0464235851d002e003c69683db093602940c0813f01b9104e1d785350a42008c00f806f1c2a00bc1e1841320b20f9483a854d20f2120c23d907320da133423644138a421474011801f002e0f6c209906508da0fbc836907508f6153483c51519046226c407514f902a1e343e58f4d002e003c8a6d14b1e7506960378e15005e01e47e6819b229a06947a6514d802e003c8a5c1c500ad00862908021003e155483c8f4d055e0a8481651478aa641dc7a691490a9e41d429a851d00be0ecc8328613228e173444e8404a293084c1158fcd00da38528a3c023002e10dc21c83db20b1451600b800f00a9450e31286230eb5450634580f5094544fe35486b50eb544f607286712277040489cc6a5226f1eac4328896a26b17f4316513382e205bc12d875505b544c62ff825aa25f0e14071867305921a943f588ad1119037e37284d681b3037c00880d880bb01b404d405b80ba003402d45d38d5e1b043ad45cf8ba614542e74631a24a0352315c62b0e9618c2896c5a70ba1449606180c103011cd6304844c84b30e3c12c47338e661d1c39a510183424402002c00500024492895c89b104544a644d87d48007000c00085a903d9449e37d85d090df026c41ec01f01a91e263c4883c8f0b1e1443751258b4e1012891c825111220ea890c5d1113b208c44d88768fa322743e84255871e0952414c78d10511f5e3e8889d0fad447e6e7854f1bb11f3e44d87cea23b0edc1e3511b818e03723cec8830f39446607780f30051445e07880ed00510eae1c483aaa22b045426b5113813a09b405c51118c5a152c317510f88161132886c36303220eaa1cdc381073519ae04180b28ccb19ac2908664946328c488682f705ca28a2886ca31173a0b8c5204a3185e20b841778a30a21744246f3822b1f8d442610f821d040e37da883cdc91e6a086478751059f1e3cbc1128dd4a2073e6479b82251bb9381e115821f1c0d44060628641053d40d60ce801d0a56070a814c17102ee054a7a1c2cb06193cee0cb81a49e733ce48148f3b1ece0a9c81a4f399e720acc15282b11e853cee15482b51e753fa679382af1fd140a679c90288a630314014853105413ce688082ad056e3ce2880cf53055640ba87fc26f050a262a814cf4520520abc8244ff9a1fe18643098ff8a1ff3fec30d909ea1fb09bc1428996a1f700e406e50f988e611f477750f7845a088c10b8de6a1eb085c11182291e1d) (ReplayFast.packedGroup 6 0x497e332864ca4bb1dbc3738730a4b720b421e52598d061d6a92bc5f708794956375833324a719143ad52518322493e3bd83aa905317dc12447bd90521ef2926c02f0111492e0248054a4931b942768730a48f0d5c3b1839aa48b179c120524383e21d1c3a5833502ee4852920c4f50e6148fe0f88238a47b48543a88334a4771b7418e52398ef2143a91bc5b303f937c62aa911c8cf308746f8451b8cf2146a91ac77b0c5d48ce3bc91faa4631c14917c87d100548b6426843ea3bf1dbc8ef522b89ee064c8bd522984aa096c3018200a44f1e9c3cd51ff89ea1dbc8ff52258732488e8f08100a443445c16d521f8142101a083c107024d48761e5867701d610fa90dc5e70c5547be2f991eea433374c6f882071bfd485e375811705320cda30fc5f504de187a90ac1f104b1187e8fa91e70c3d484e3d992118f4e03f2454c7b9115146e609491b9016d483e101823aa41b011c0df5149a29204a2905c569037d482627a850ea40f478c07d52058b8210d2901c821114d48063c385d0a3ff065428751fd88161cd28fdc19322f947e608d86f109b147de07d87ad10b547d60c491f38ed20e6a8efc4fb23bd47c63cf8808a3df027c21e51ed8a9a166a8f5c8810c4147a62f983cb080d479e4058886a3cb042c081812723c71ec43d251e18f5620228efc1930a1d47761e583f6a3b7042c36d91d988ba12428b9d1730171475e4168796a3ab17fc12c51d38c120962125c5f70495470e05c91730c4146e63ce87b4a363136c8bd51a58f12204a8d0c0e501f9465e0c8915ea31f010c02281808017002c3de51838a96165a8b9c7a1110d014e00b8052a2d70e241d651698bfa189a89ec09f017144ce23d8e78a25f17fc12b51138fea0c6a816c0d10c960a826fbc00d00320372696c87d0e1122d6381853f0e0922ce0ce91b091630e3c8c748af896a44f2456d1c11da522ae1108df691470bac897466b830e19aa298c1a10a61228613991c2913713f48dc48938dc640b2445c229234122261c3919691070e3c8d24865850645a2431c38122e521661d79182904716ac8b5480d82e644ca22fc779104510260198d2c873b0e041ce4249870e09220f6c19b03d90ece1d984088593063c88941ab870a0b220ccc199035506b60cc81ac84970e1c125440587661012162c38505890c661c18318849b0e1c126439987020e621cbc381072d0e561c0839487870ebc1e143d187620f421dac3b508bd11861da8460899713f4265443d8a0210f2263c4fd098d1eee40687ba9017203440547f3901a1fca3d6c80d0f591e8640687a082d721940b5484590ca21123dbc8650f6d20ce43288329043219442c479f90ca1e7a3ffc86510411eae43287aa8f9b1ffc3e647958ffe1e52005c863001520de43188368f27218c3c9488191062202418c8831061207e441881e8fbf220c3ef48439126210a3f3c8930fcd2136449884c903b224c40e487d91462282420c8a310811fde45187f68fcb228c3f247c1915a1f023c1c8ad0f0521564568854909322b4424482d915a20b23fac8ad0fe91fae45687ea8cf321f433c486190fa218242fc88910bd209644488248fc322243f0479191121e42264c89b099120e644d88388e8b22cc3a2486d916a1d12435c8af0e8921a645887448f8322ac3a24679911619e228dc8690a351efe436851a8f7b21ac28d416b8f7e05aa3ddc7c102d51e2e3de816a8f071eec0b5400b8f16002a3bfc783001513263bf800a863f0e0c18f431787060c5a18dc38306350c761c1831c892313f4264448d89fe1232247c4ff0921122e27f848a887f13fc247443b8a0210ea203c501087d100e1d9840288030ecc20343c7876610021dbc3b7078d0eb60ca83aca34f06748d351af833e46ba8cec38b233946ae1de91aaa2e3153c8b842d180920b428a3c383228d44c61c79130a3a3153c88e4257871e095a12ec38f04b907ee0cf81fa83ff067c0ff41fd833e07f220ac3bb08290b5e1c682d685b70e3416d42dd871a0b72233c3bd08cd0cde1c5833686630e2c198432f87160cba0e0c19d0381070e0ce81c28403067c100429b83420a6a14fc1a1053d11be1de846e88d30ef423441bb833a06ea1eec3b907b90b561c682d485b30e3416c510d87164432151c1a105450a760d0829c854306841504203833e080a1efc3b907bd0f6e1dc83da87af0ee41eb43d987720f62236c3bd08d90e9e1c483a6a327067c8c95175832245d23eac1a10fa906961c681a4a39f153433147a791261e9a8e6c5290cc5214643288508fdf224c3f751cb8bfe18a28e4c191075515c62b885690d95471e2ea85dd0a65471605380a30051470e13a8277137947068e0847509023b228e0ceed08f63b2a235c3bd08d546fe0c4833f237b042409351bb8a96166a3dcc80d0f7146e608686df08ba132272cce591c9d0f1e01b83c6a36f15a42cd51b58bf617e42994891912622428d9c7490e9e1caa235c64b01a211aa8d8c76d205a15b429951af877616f4299433387160cca8d6c04700a546ae063846ca35300d406b801900a5469e02381c08adb15c42b6875aa34b07c419851a384e22dca8d0c223045a37228cfc3bd018e11aa8cec6e70665396672a84771cb140b63b6902ca3370ef42354059806a01628ccc3b90ace0f6a0dec19d0ad206f28cbc09d04950cd61c58334a32b)) (q (ReplayFast.packedGroup 6 0x310296fc03d22394b762aa83b6a5b71c941bb52d98a9e0eda96bc63f23554b5664a92d319960e341c482a706123332969c38b071a2a7463341bb871a0e3c02381baa55f12d495752d186a2218a967c3830dba1f02966c7eb10014b2629483db25914b2e0cf819d04ad4b2623284a6a58f1dcc2c98628a4a7192492952898052471494441f584b2096c0fa81b30a654b1633884b10d394b0e2fa845704e21882960c7790a21495e05092568de3046c37884d6a57f1dd436652bd8eea4ad2904c76f241147c68f8839ca577042495cc6dd06354ade27a92b6a2f706548bd52b78ede17b41b48730a56b064c28652b386da0eaa955c30725554ac61af834b163d4abe072867109194ab63fb886aa5571ddc8af47b591021ed2954cb17254f0bac07186730355380e701822b044a3cca701ce03043e3762952d2a51bf6087c6e552a58456089479251059c3208747a8507b9f2a409410e8e408d371a6c83d869921e51a6e34a869b20fd40764458f950436409271ed1051c7a08ac10f8e009c7b407410e8e3ca547171c38452a181ea129a94fc6710d41033e07180e51625032e06780cb03014a761128f9280a7003c029529b831a0d443b182ef07314a661c6830108bd4a5e1c5811303014a56277850ea5274a4c229845718094a4e4f3845113954a463bd9134a51b1d1c37586ef222214ca12ec1af04b948b630480ab089d489e1088c98a4273c9c6fe82111f810b0e07582c2a3c70c741cd87f71005470e03691b18b6607fa8c3c6410ccd167e08584df024d16762ce851d0b3d45260c3879f0f6e45220dcc0a70372096a84ec033013502be0848383030e427409180af205f40bc3c5509d8f6640be3d380f8a047154433143ad8c120eb280cc25502f60b725d9c5bb04012e760c281268e0b1b6c3824abb820214c63d587f08263484c096400b8dea002c55d89bf17d219945eb865b026213dc8bb8b2d04fa408c26e8be5230e4062098c531061a2f5c32d84f70dea19945ce811517ca137484e81311dfd2e765eb838d0cb61bd43328b9d23623a225cec38d137e09f459680992362053a298cbb317ae196c37a86650a622e74518828f1d5e2a74817453197ae196c37a8665137e0e342988ffd1d1204c48d8d18f232b00d402a518788aa143c0948bcc8a6313dc48c891b050609c413e8ae916e62cb40d79281013207cc298817502ee0b6c3aa825a8a630e340a7918f24ee00d429880ed05a945f68c78054a2ef02641b39194977f04c48c74bbb851e451a5d2c28f063527de07589f695771df48be4a9d818a0a6a54ac0f5094929b6141827d15a127de27f83830cee0a3c16387f310d9248e04f809d16f5248641688492386101a45ac25b036206e41874889a38a096a3f4c3bd077613521d6c0ab04b50b0e33b82c680bb1cd48c991d280171bd40058aa91586256c1c4877d075a0b7c55d86650cb60b0c28684a913ee01740c587e90f56040a161c389075a0b7c55d865b0dea199426d84eb15821b6c8c388a50fce017606c8e89057a0a0c138827d14da2a3c5408107247a2a541478a9c80171bd400589e70cca2754271865b00ba22244f1405d858606144a1400b8dea061c02e800b0cca2f5c271865b05862f94444c4eb01b219d2161c10b0db60b0a094c40b025119d632d8efe8ca7478c091451ba45a20ba265c7bb1069002e8d8800a83d3475c05c41298e8e1d2c26c81770899002e22b800b22f21df4287836123020364275851b182a2cf436d88888017115c37a86650efa143c27584cb03d2036428d8c151cfa0a0c138812900162e1228dc65b1dd5002e491892117ea2bbc00581071749132e36e86db177d07a637a8665030e132c80c865b1776042428d81e9024d132e37a8665030e09c4094851b251a2e12094c6f50cca4a345dd41078602457c03fc7490e964a0a005c5f3013e140436e810907061d840c3828f228e1ff43fa87f710421edc0b5889f10d6132c083812901d2194c45a867507fa0ffc03f800a9113020c2e38761030e1c1445387b70259157e454812883d31ebc3db87f5114e0c748c3819b0cb62e144918c1509fa07a228dc10923a6079418e8489824e1edc3fe42c3824e22a48c341e98bea027436e83830ec21ebc3db87db0fea21543c187c1114e45dc444831b09220b0c2af8653116a07a4244851a80bb061c5f48389075a45e4948836100b93f260818e07a44e02d202ecb4b07120eb416f91790efa143c8c084db09d630a460c810b0db6196c09387b30f6e1f9c45382bf0e0e084c10f8e0700ba3f22948c2df030e2f04084877d0d86143c25484db024e1ecc3d3810314c94a3e0df82daa51b196c06c8eea80bb3a2401c805ca51700e404d528983e60962943c07d04754a060d7825704aa1d549405285880e10f42ad87bd08014a0e0d7825b250305ec16d527f8ae601441ee523d86c248f293ec1f123a702ac8e946538ca61b5c8c3527b883a18b291cc193247149e603c81fea4ab0e2c92a5277806a463c01452758f4e20141ce52738bca18b2938c03524df031406d502989ee40a2936c51f0a5e199a935c77d032a49a6214850ea4cf1edc404524389ee465291ed24303e20eac0b68171247948563a89214a477042491d410f821e0444014523b869648ea932c0e30201470e3a0843e8b0316048e15263a44e02e2930c79510f5) (ReplayFast.packedGroup 6 0x80c14d860901560b2c12d4ccb864208021b9c373048133160318084997b173c2e6865525d11f4619082a0880b018c2d3840483df16a410c81ee8eff1f443bf4cb98d164a82648c0630b4e44842024c858fc21f4a640c1c71e7531f60188549078531c63b3839918df313c3504c3b87160e2496d430b98e631c461f82a3061630ea636c6bf23010c2e636830b18de32141578c7d192131be241847d1922320497b82a718dd0c2e643830b18d132d644887f8990f08bc667430b98da0c2c1578c9086171524018838b071231b41e188170f9a0c2c102821306ee1c94645430b8a9200c403d838d07123cec15381c5039631bc18586bd190d31f61c5838902961c9c1bc4c7198fa31c2658c723194f15443344c7d987e0a8c63e4c9d8546326e1558d1298fb0aac63645d18b52174262fc6bf0cc9313e4058898987f0a8c6518c4f187e327464d8ca1055a331497b8cb519460e341c4830d0d7a0fc465e4c558ece0e7261fcc3f18ca051406c4c53818e43ea627cc3f07160e246278c5318aa31940a2837898ab315464d4c539936314c62ac2a51941314e62a8cb118ca00e46294c5588f611dc66287271971314e0a2911a989f326c61f8c6500f60b041c5838d071e0e241528ca1028a0dd41178c97193209145ab4c418ace4bca151c2a307160e3454e8c6488031f3c0d642a3851a0a8c2a4854726110a8e2008b79054630ea2dfc5a90b990a8e1c5838d053a0a8c63e8c41192211ec635852f0b7e31a4018807b038e081c262c4c51e7531061c5838d19952de61c5838d153916fe1c5838f260d13168ae87ca88030e2c1c68a9d18e506ee1158f3a80f701ec62092ff03764c2c68b41bd8f0e17320ddcd1d07d2310403d930b1a3101ee6538d1d0a7a34c498885bf00f600ec20d8425037606f479d87c710f210041f48d771b1644b437c8df11b29100668e81bb262201ec2138d2e83774c4403d841b084e16fc6988ca71a3a14f462092ff1ae2358c6af86130b4e173443d87cd261e3cea03dc5bf1a62329c68e853d18824bfc03d81bd1e7606ec3e38cfb10f24cdc2d485a719ca4c0c6af41bda61e31020ddcd1d00f616fc6988ca70a7a3cec3e3887907d2340c99b85a90b4e339c9818d7680f736449888d1d037a310497f875902fe1d341c783890832113c317807b189e31546298c5f188a186c21c8bcb04da2de203dc17f2622106421185bf1a62329c68e853d18824bfc1c6838f206a06740bc81bb008e00dc0e281c31e76149c3e187cb22561e4c677807b0052341c030930525f6358c6bb8c790b56031c20084c508094bee0308c4125fe02c467d932b19fd341e68e8c4125fe33941f48ce699df4c4421185bf1a6231041c5838f25f608c4101805f010a022467780b11a0e048467a4cef9b16048469b45bfa6220efc6538c41267a16fc677533d9882081497d8ca7043a084466f53119a3a310497f93111a3a310497f83ef07ca358a99dc3e519f54cae2d58439080933be620820525f6329c621821319dd16fe213841b0b7e33ba988cd4107d23522698cca700620a9c1578ca718824c44691932b25c234c26c8cc411a3a4bfc6b88d2f87d2364268ec1bd18824c446978ca7054e347299cc26304f22dc299bc537188218542e68205041a089497d8c42994f06f465e8c4125fe329c1f48caca66b011c8ca478f8f1e44ac20247d98fb21e4c664532f84e20a1450d41bd98820e341c781df037933be620820525f633bc67b8d0d19be109c1088c4499df310410292fb043a081c9978c43084e33ba995d32b18dd4cce31f919aa663153488e532f840a081c97d8ce0a65b1aec2ca532b854e4c2c636532980c2018c67093031a894c9e12082370b66080a68ed30b1a394bee1c5838d071e07f497d81faa64b2b1c1368ac8a647052406b53218f0a161298fc0e5263b4a7c98dd13701f94c66142827116d54c5e2a887230cc14c562978662a627003400c80daa623076c0dd530f838a06ea986c2af1a254c2e1c5838d071e0a7414d85290032070a984c38b071a356c6658d12a60f01b4101530580c202122dfc75307161d641c6838f040a4c1429385bf0386005c0fd530587160e3c102821f042607f466f530387160e3c6c2c5bd00f2080a262c4391b1613146c2530192660ba449b4c5f8eb21d34317817f089e317c6278c53188a10e430d89c8a5ff0e341c792fd8ae601440e152fb8a4e005c0e152f98f861f2c3e3912b0f2621e4202808508aa173266ec06319b94bce24992d580920f72969c0630111457640a83c299bb1f2c3c9808899b318fc33042a387160e34068864b0545335e01e91d099a72fa41758b9a999f0e2c1c792ec992b0e2c1c792369883310464a4ccd8a6e4572665c64105393326030808898cf007c06d4c41a5aa07149698ccb054e0aac1578c67199a333c66e8cd925e61af466b853d01b20514620802d1e7633243c8c7910f8d33261c5838f023e0514620808900be01840318cc919a616f410152f3a5a6332c15392f3199933669698ccb055e33741558ccf18ce0e2c1c4820506ea0ddc0a2872519b14bde1c6838925eb1afc18652f3871a0e2418652f18a9a199a977c7230cc94bb603681faa5d71f143c287c710f214f410f86150b9a4ba628b8584a33f124c8cf52e78ace0f72972c03525c7031c06d52e1806a37c266cccd90456))) (q (q (ReplayFast.packedGroup 6 0x4f7603682549627039407184bf16254f6e33b93d9879610fa9ebca0b050a24ba536ca6d13094f569ea826f05022b1a9eacac904d62bfa9e9c10101c2038c16d8b16a553069c0d792a8a7a3058409153cf85b206940708b43096a04029e3cb4d278313d439553b985ee28421b8d35b0c120dc29dac97d050a2c9a9d1cb2d273f0a144c25069a0d21a5c873535b930a41261388b0886e30e4419c898514262c6459b904901c614041b88365150202bc590504980162d3a7b3cb3f0cae2cf2437c14510dd3d8600f809a826306140984f5d9eba09c413789789ebb2bfc14289729eb32cbc7a2c285130d3c2e78582850cb625f2785c65b164d2bb628f87510e963d749da935b2092088c10693a51ec63d14789854d00da1cb47b381ff04a23c2c0e6939f27462bb42c893aa95db088c1068f130a3e4e9403681ff04a23c2c0e686090a9a3d9c3a8874b0e5a2bdc57686f91ec2107c9e08f58a7471d2c1d38ae70b224e8a9cfc223277141263a58f5d276a4d6c1d38751278e2cac82483931e9e1534396939f1ea541263a583a716561d447b1854d0e5a2d349e78acf0b2241245a553cf9e8a1d2c1d382ed16554f1e3a5935b074e1d4430c93b9010e153439693c7165e0e4c7a553cd81ea06bc16d53c78a9a18649e353c990d222441f1869ca78b0bdc505535b8e964f142a68f6304464f249ad8b2b2392036472d535b8a9a4d6c7b153cb8f2633129e4d3c50a9a021a9e2c7510e961cb49e2822300b64f245a686fb03c23e5a9e4c05b03c2021a045c6730d49021e30c8f868003022c0008086a78f1bec7c553c5a6f23d8a9e1d1c921394f067ad84391eae4efe0249198a77b09e413a8ae6a77709fc4c153b98c323d6a9dbd3b712f20a044af53b785060a1456453b59eba3d949db93b51ea20acc7cc53b78a9a3e529dacf5d00b607847ca53b38ce64ec630e86a5275f224443f53a9a7524eae17882ef14c94ea65f482f7147d4e8e5f5865717d14d6e1a8935b16994e861778a10a56309b458350498cae0bc48244f938c363e22591cf9306a20cec5914f93963a0d1c5974f81965a0bbc5094f7f8fd64e827afc65b0cb22d3a7aec5210a3e1d443a593a30c363e047bf93a504460834789806d03fe18241f78f550aaa109420d872d1ece3d847ac86f91836301c23f847908723d7c7268f5d233e3d5a7bfc61b0ea21d2c7c98555078a1cb459d8b4d07d2196c9258f7e9f27186c95893a89f03186c28f851d0ea21d2c7b293ab04124e9478f806d03fe18241f78f710aaa109420d872d1f323e4c7c086fd180e10e47be93ad80920f6a9d5c61b0ea21d2c9d585550e5a3e6459d865b16994eae1f78f70a5634d6c95853a987de3d529d3c60926ed4e969d282230442376a9d2cdcd044a3d929d1cf5b2746088c7c453a38ea21d2c9208f890c2a3d6c958c74b169a4ac41a8835d1656443453f53a1911a1a82958cb4d163e4ac41a091c916554e7e37d8b4ca73b005c0ff539b80ea07fa9ccc25103f94d6e3a8874b24814ac653f92b116994c7e22b935aa5d712d498f5289a5964a220fad18d03e94a363a8928c916b029c45a515b8a86456a68bc4b11a2d41ee0ea92ea9c07380c83d52a38ec24a8a932c18b24c9187e3b4861e8ceb138c33a48bf91d222fa0ddc02d03754e4e01783c2a2b314dc8ac51e988a247a28edc4df23b54e3e10c9392a6e3077c9c752bb8ef6457a95bc0f126e14a561a592baa48f1b9c95b518583264a52411c189248d0ebe1d791848337066c411445f8712117a8e1c23323854e5e2ad855d1f5d3f5610d82071fa94e561f483ef1ed123a6134826311d122fe45f825f11854e4e03085a903d94e4601a80da952b1a2c54a538f8a9a1aec8db538d8ac615943ad52b383224aca9c5c673058d4e26036806904b14e1e0c9850aa70b00dc02a53838eaa1d4432691b48a5714ac2918594a7031ba49be537f809e0f629bec11508c613cc26b52c9803203bc964537b8b6a10529bcc1e100b54dde2b583daa6eb1d643aa80f3094a4dce0268180a6e306d416d536f81b6053a872c3e507de3dd286dd0db07ca0f8487250dba1b60fbc866536d8aba06b29b5ceeb055e3a4a9b4ce91055e3b7a9b3ce99055e3c0a9b2d25305414d8e0c680fca6c306240c7818d12554d7e42f883aa6bb0a3c15e535b813e20243cf80b8a6b31804299535789d6102c9aac1290a1e05b40b884d90ea211329a9c09f08aa17cc2035351832a1df4286534f80da08029a6c74b0ea21caa9a5c04700a94d263208662a68f0c8416c40dd818a0372985c03726154d1603681fea687052406c53418cb2306a99fc11f01114cf6016853d043a075479d5337976209c45af532b8b660802988c6411961132e265843ca61f1e8c424843ea617076c8d6405980920162984c03d25f7154c88e52f98b6617ba974c64125b7031415047d18c821f42956c89110d14a8617f88aea44701e42de8414a3d71904150515d802e026a890d22f0e0140d619083769b2b005c20a4d9186420dd2262c0310989362e16e830c9aef00f406d4829814220a26afcd5f073935c636f92ad1775358e3b483969abf47ac4034d31a45e1c0a697c0c708d1347602483d89a331dbc27c92b49a2f03943b382fd24460e72683c0cb233533be02081ac99cf1fdc18d4ce580c6169c97c42cb8022003c2de8321082a) (ReplayFast.packedGroup 6 0x6b2074c57d27464fa49eb93b5097242f41f290d281cf3d7430494172836090c0e285f1008e06bc1289377282a4e9c0168f3b01d2039c3e140e99fce3f7c1f28fe281cf44a40168f3b0f961e4c1c28501032e066c03081eb199250440f68109030e027c28c84cb01ce03a426453a79c824e9c7164fbd896e19543534fab9f563ef432a83c2a8372c94142897aa7874f0ca0d53fba2d64fd650882df06020c1c58b8b4b097a4fd48bc53c38e964fec8a293c2800716a42e6887710f644a43e680031e75507632a8f58a83750741ef941b00b5507e16f86570d4d507602d941d1656260c1368b072837506ca0f541d80b63d74a0e941e99df1584677541f806614843a8875527f601548a28019008606c495b909d2452044c14f8332a83b3d74a0dc1db006601548a28043008a42749148193252d50660b78510a82f115c228897aa82b2c34142897485130a240d6541383120d5c4315411805a1e449824001805a00043c8c7911e754fa636393e89f1f3e3c26c540f8d8e16729ddcf93025704ac0ac812c9f27195c3b087b30f6e224445391910e121cf47c9415b8d4e225c081c7ab01ff040c0ad80fea76f087c10e8e030c3638e29d3c3e51c6937066e086151b854e660b08126a3bb19c4072857d23b9382e10f9109043a4e641908e43055e382a9ccc5210a3e087c884821d0402390c00f82af0542382a9a3c21b043e08747125171912e22343db87eb0356056c9e84f938c2a1a7a7a8cf531f262b3c4c18269160d321637b93b727752bb61ed80a704a90aee0df8051274d021e3a5875515da0aec043805b190a457c0b793fb1bb63d448b881e305b616447be51718a3e14743aa804704a24e649a381c29efb501413e911e990b0aeca07808700b6376c1ef860904a2078c9df8f7d190a0f847c44c858aee32148b853c1a8224eac9e0541184f609f4a0582e51339503e9fd8aeca81b09ec13e89b6a81709ec13e89be9e1b07640e68f0ca8131d9ca005407971e098c4f35405a80a0bdc1728932a80b26941718942a80725bc13e8af4a7832fa41728b9a9ea34a947a8511fa23e0bdc1728a2ea23f2eac1718a6487bf0f7c13d827d04ca2632527c4b1096e293a043d379010d376e9e08dda990b089488f4289990a0a22a00c18d24494ffe020936ca7fb2e4413189e8826b01ac09a408780b62bb404382baa77b279c13c8be8810f076c28f851d010e4ef49fd8e0307d20fbc7be804900aa00dc9e7d3cf1ee14fee8a28033026a4fea043c08707be18249fe8e031f120fa49d68f7ca7fb45bc9fdd1450eb24f96019840922f94f7602284a6a79f08946e74f7d9ba208947be4f539ea609f4132827712c11bde37b88a104f609f44b153bda77a4f3c7c4806d06c642727c4cf89044a374a9e9c4f10e5506fe02881bea27319cc89c92649bb73c7c1058ddaa79f3e249de8225269e374a9e3c0a327b94f06112820d1b8d4b363b3818d25994ef67c4820d1e314e861cc8c4f0d494dd613c845317954d0632c84bb1df52e9e07280e3174d4ce632b9340a2df05dc9f282548017002c6175165a6361a827c7c11b022a0df27a9cf5312da097c4ca4f5384c609d456e4ee99282098c5114c9f809e12641ee4ac98fce1eca1efd339137a09844ca4327864e1e041ef46f7a77a22844b643df8c121d641ef9165002e4dd231ac6f70c6923f6147938a91f31d443a593c0864f182419347818c121d6424c9377002e029c8b746f78c36186478046359dd2185477345cb8cb23c0c30a8f0485772bb456493c727f2016c19c87551f1e2d2c15d81df14221d9c0c682fd097a0e6440287a727a50aee19c805b1f1e2d2c0f180471422069c3b3838111f223f419c85350a3a17c43aa818d05fa12f41cc8f51193e3d3c40288010af21e9c3f387ef0fb604049548167160e070c12693cf0b520aec7a986910f821bdc31a87810b953e3e3a587550b221b2c9d08f8e85770a3419c864f05753e3e7c78a10a7f345ac59553c795922bb416f805b278e0c041838a1127ef2c5c5a584bd27eb038c07f93f38ce61e8c3d587eb112e0b1c1478b1f06ca2d349f6c75f0cae1a829e3c33916564f1c5a58a110ece0b7c0c684bd27d70e6440287a702054f1e0f082df0ea21d2c3aa8305162e28447c780e3031a1b2425481010f4e201496893c6a7d31afc2ab53bb959e4eec595515d801a45727c7c64f0cbe2d3494d88050fce0afa564caed1f1e45ac56453e39f160aa479f4ac9810e14843aa8ac90b22077c9f593e927be4a0416d82d7064203b41504ac9a7c62b249f553dfa7be2c641708b2c95930bcc1778ac8a7d34fb417b93e8a7cf3d749eb81af05c60bbc58653d59066225a09ac13501353e4e7c9826b050625ca437c03910dd3e3e7c7808703c2167436386c2a6eb013c8b7d22922a60952193d37707ae005c053937524520c9c12a47d78fae06b27c9c95f04e22b1a7c7c08703c2153c9ea859d0c121b1c7c78619277e45bc7c18f7587c63dd27c7d17127ce3e3a043cf93010e3e527c9c6151f254fc6497827114094fbe57d827112e94fb6505826f14094fae7a886191e9547761e591dd087e212440d53e9a7d22cb2966d2a7259a0e629f4c26f16114ece3b293b2a7cf0fb47c44895903e22529f2c32700ea48a24fcc92f050627e29f1c9f90502282a9f0c2f727ad4f7e17282f11619)) (q (ReplayFast.packedGroup 6 0x1d163048b351656063c3aa8b4b0ece0bf43a281e3061a37946f18b429bcb039440d81190201378e59d80f519720b7406886592722056c76983e51dbd20c6642803f0a9615443a587551bc218246f2827b050a506c6f193a30d960c1436484bf05be5054254897f10624f5a6f1cde51bc200fc3b485c10be2182413d94170afa187443f87a727ae378c709c4bd01fd37966f08609007e152c2a8874b0eaa379436583050d9212fc16f84a91c2609f44da8937133a20c44dc4e13a7ae506ca0a8831165137966f0803f0bd237949eb8e0b84fa24da6f2c6090a9617042f88de504fa502c4da89c10eca15f425e84510c3a21fc448941f03c6069c0d780e7133937962e085f1282e4e8c7ac87650afa187443f88911bc63ef49da4de38a960b7c9f381e29bc30f7c7ae48538eca4ec2427c0ef08d920c607183cb0cee10fc427885310621eb48f4815d020137067658ed707ca3bda088c01f02224dba696d0db2161336e8728f6a903712f4072881a997b038c9c54abb8ea21d2c19c83530e5e13e44ac489581c6194a442d1e126c506664de8b9b147e038c953818b0331206e1e58671087d1ffe9b38e5a8f7f4da47284653830a194c07e4745835e2c5c95484bd0fe21eac93246d789da1362073c57d097a039a34dc3df1eba1a664c1866fa5622caa328c18d069e4faa30bc0cd030117366968802835b0bbc1708a0681d309147e54087a26e1a8201fc08700b64f0c28f874b01d2182401f821f221208741ef81fd03fe4434007801f01aa370a01fc03f13061824583826d27f62caa0ccc4bd157503a604393c301d2087c10e851d0332153c7168e39275a0f8471a41998a3a380c9d68e3507d238e2074c51f0a3a182c121808700b64f0c01f81c50a6a17c43aa8983166a140404f845301d215dc2a6854f0b222d2c47c8b4d0ebe07840ef93ad22d62cac1c0818f033206b40dd87c710f217342d385a5087a20c43a286730ce22c5c5a1855b81ea0b6a0d6c09f1bc202d43cb882d087a101c2d38cef229e17320ccc1c50be206640168f3b0f861f2c3e788151f5633bc34c8407105a206a0ccd3b91c31065e25f86d081d3021c02d93c301d200fc4c18b3508a6027c28f851d0c16090c0e28535275a065c0f182df0ab606ec3e187c70f8a44a43e788790f0a06b429a898308a64e5c2c285f1142212f40cc83e527fe3e942aa8fb5197a2cea0ccc453013e3ebc0cc84068ab7078c16f93f51c5e38dc59583eb031e02d43cd8a1103d71e9c07f41978a3a4eb428f860b0486071429a8251035e076c58b81eb03761f0c3e387c522521f3c3f08785271e06b41438fcb032e3f820f5c74b0eaa38bc71b8e1307ca38a42aa86cb1c761a5c5a540e9807e260c59a84530a3e14743058243038a03a20ccc199105e1e9c932419785d2156c2c240e98a6a14748718e39267a4eb43e187c521961f3c3c2855b07ca4ffc2c290af1f6615549859068807f03a42a6803f1c164d1a074d3b7007f00fc07481e122d503a60e2853501d2065c01681bb0f861f2c89487cf0f26185430c91450a3e06b430481ff1fca01849c78271010906b628f851d0c164eb412190c9271e3f941288cef1f61065e30a86191c6d03a68a281c50a3e14d40748e41005a3cec3e5879321c6505c0588609260a07fc7f340e9807e15f48bc916b032a0b7c180830706e1039e3b288a2807f00fc1ef860904f609f44da821d043e14749d68e35079626e40738e030a9a078472182b51c31039e2be83eb281612fc71e403f9eba1824a0d8501048607140cb85350a3a17c49d6803f0c2e1854073854d0a9e07842c881df274606b401681bb0f861f2c3e691290f9e20549c7869b079a07ac07483b10b861efc32886d70cde3eb466d93c88d373d7430494171eba1824217843521423f84866807926f62164278941c835b3d7430494172836090c34d83cf079a37840d687cf0f863cec9f080311c1d1a6e9f08e1081cf00fc28e8f5d0c124eb40e2853501ce0fdc34d81bb0f861f3c2aa86151eba1824a0b941b0486071486481eb1f763c2c074469b8c2a3d7430494171c6d0fde01b934a81cf00fc30a851d1eba18249d694172836090c0e285350d361f0c3e587cf102a039c3ff802d03c60b7c2ab864f0c2a185c7ae8243038a0fdc0f58fa907c63edc9f493d702b64e8a1fbc2df0aae193c30a8617214a216444293a3096e0fdc44a86a6910b4fa49eb84b921a11ffe6f181eb1c65039e29a81c50c2a1a6c3e181db01cd1a6e79d81bb006238aa073c6150d363d741219129271e039a34dcf5d04a24f9c7e740e78c2a4f9c70b403f8a3a3d7430493ad282e071429a85f1007e15dc2a6854f03c216440ef93a30eca187443f881d0d32039c3e787c31e764f840168e1881cf3d74304941b0486039c0168f3b0f9620540f5869a8d33417486e869907ed1a6e7d580e991f23d62073cde503d638d201fc51d1eba18249d6853501ce0efc2aa8037007e03a2200c4010f8500fe7ae86092836071401f87cf0f863cec0168dc10a334e44264c01900a900fe0ed8f5d0486071426481db1eba090c0e28055007e00649b680db1cc903a67ae8609282e1d2c2f887550d964e8c3b2857d0d3618741fc87ff1109039e28e8f5d0c124eb4a0b941b0486071429a8e39005a3cec3e180e70f9e078c07484c9a1b23ee40f5c3cf079a) (ReplayFast.packedGroup 6 0x42f64618285215723cc47a853281e7128c24f80f307b5429e1de83b9093d20360d083bd0c9614ca083c301020e06bc406506986024f32833c2e901152136275850e858719dc07587510eaa21343f782c2a0bb19c4424888d0d49415e32c86a29fcf18fc3644fe58cb2056a462d11909490b0e24682c308b60a3432646a78c7e199a351c6a70e721a8a461c8c5118614ca7dbcfb716e93f8e4c2826d16113f8632a870295bf1fac9c5496f92de09d412f899692df2b7c131896e95e3196432b8af09fbf19647b34ad3913e4642081c10314d52b364be8269159902060408ad2909f1294427849e9f9f01c40ff4fcba1c242ac1f290c69f93028428dc0eb0a353eee36d810b1f731c0c45481269f6f2dcc32a8b6a9f6b195c32d8b849f67196c7824f119e22227a7d8c89110fa0f3632b83cc8a370f2c33b851a9f5f1fbc1634885910a4a6a5a3c4db246613ac5408b47030a47922e6c75f25360d4432b85cc9f5b419c82b83e520993eae17893c49f53436c86283e9214d00fe01f805b15eb163c57a4ddba212376a7bfc93104c224da580cb2504da2c027becb0b04da2cba790ca0504da282a788c673259d38d616f83010d4219cc49946539c6a0d640b181670ca538ee09588a90e1138d60c580831f912bd62ef862a86331fac3fa82c5048a0c624afc30708bd09ce57a895f1c6a09cc12f898c9c6b25e4133897292bf2bd44af896104c2258a57acaf504ea09fc1348afe95eb4c9413c826315b12b8607a82dc95a32b84131897093f32b444c282691611040e4a4826914dd02064c38269161500fe08189f91422020401f854b0aa217043a8874b0be2250477482750c1227fc5258e3515ea140404f8a65223e28bc1c28673032a45e419c85110bd212a453384530ebe195c3508897111a223c41987c110fa10f436d870907f6298426d8f8e93f33c4413e8265007e15442a5808113f238d43a581030b8217c44a189310c122bd449c8f7d1266114471d4f118e9602044fc8103007e15442a58e35142617042f8892f04e2115c5028af5140e0b9471dce3b0952459a732c0eb091927e60818e65020627e2785c72922f53b5e4fc8e6584ee09f44964de98cb2397c10e8dc49ae30e146b84ddda80e2d2a57ac301159706bc0f14a6d9e42082c6ee492992ca09f4565470594da09dca0143cf8212194a144d36b1ca5040e040803f0aa6152c2a8874b0e0a45ac8bc82df00b638d418093f70512501c25e83cf06ca1dfc08187f08eff23f41318b590efe2d8a47ec9a3135e1dfe07188fc879f47ec06c93391dd60ec6781829187de3b4a144c03f010245e430485e90aa2152c02d8e3522d60e4419c81950e0a002c3a5851104860c040e282df0b82148428e87590be2076c9d6916f231e0154008802b006a0a7c25487bf07620a240c58af50f461ea43f5882d0f3a27245d68c071252038c953938b013e114c1e7843d19de0a4405a80630efd272632b89c895eb12a407f49c98ebe1e943d5887d112e0f36380873d0d410a264e489a313d20f3c1e680e30ce61d7c32b82891efe06aa193caf504ea279a15dc2bb064d372e7328dcb040e37a2732c21d04163c4272dc95904c62a32728cb4b162e29fc07193f3030a03f2720c20b1b9d38ee2be93b28e0b1c1402d4e378c3a4ebc3534e338092112a382c081007e154c2a585510a4214743ac87051c6638d47178609275a45ac0ca917905be076c8b785e906e2463c13e805513d6004401a829f0f7e275432d87ff07ca3b4a71ac74b0eaa0c1c3654e338e961d5418081e30d9606bc717d35b10a7099413e89968e0b020428e803f0b82152c2a9916b0602076c16f9179032a154429087590be215f4382832722de463c02a8011006a0a7c42987bf26ce38ae1f08f6e90a712f42be87650c3a07ac43f4705897a15f40409179067245ac16f8765007e170428f851d0e9617c43058e1901c619cc0458853112e223c22b87ab10fa45ec08084db0e5206149ab91fb12ae1c144ae4e19a7de378e132827d13112e9e36d92ac95771eac44b808a922b042444a408181023212418c4eb0a111d160b684d681031d1404088310333066451f451b8a36101a0ccc279128102063a28831007e152c2a8874b0eaa020413c818d03321b2c18286c905be12a425f8ba702021e8c42489150c1227244d193db13b524561ef874483331d144188199097a4ef2488c4bd097230620ccc081031a1d1413c8831007e154c2a585510a3a1d541ef93bd0c124eac9d689c91bca276c0cc940901c6268c71589d283330d5455d89e8817b0bf41738baa810320c401f854b0aa21d2c3aa8081095212f43648be8810320c43a2803f0aa6152c2a8851d0e961d541ef89bd0c124eb45e58081277a1b2c18286c9097e0b7c5cd8ba71bc62f72040c3df0c122f2c4de818b26ea090c0e285f10eaa38646f28bdd00ca38ac5ea4065937a027c280818b122a24445cd8199070a038c93287a30f521fac41687830f3a4e2c21e8407017a019405a83cf19de02043bf4e2b87be06bc07a8cb905ba196406893911dbe3b4c1f28f029c330b7c17581e3035e2e6a583ccdb1f0d1d164188b2b007e154c2a585510a3a260c1368b070c124eb4508874b0eaa1d1425484bd0d922d2a3a2c609166a1d2c3aa87450d960c1436484bf05be2c5c5898b431bc749941e58677261d)))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c07e80e101ca0b6416d88e7052e22ca47ac755010224047d580d9007e021c566827311e641a4647874b11ea25e48da865911e23464320918105b205bc28748f3830a2b34043803f191e12ec479876702ea4faa479c03f11e623d44bc91b50cb234641ba9209052e1d540b78e1983b60b7268cc751010e17e401f88f311ea46d495485fd164a140457f929f1d8607f458e863f1cda47a412280e51cc62ca40da8d189203020456685fb0bf2021c01f87511201323e5938b0304da25f25a4cf7d130d24067d5837f01b219947ef8ec31d5e2c8c186929f229e2402566c2c3010e1a62477c18d069e22a6863839902c220243db8126908f06341ab84e310c6201440487a70f6e38623dcc12711524642040d1ff097a45e41be8fdf0cca0364728916b05be021c01f80810602211c4a48a8314e2062c3dc4847991e324c2fe85f90ea21d540c2884711de261c5858b3f1636027407180fd0f461e943f5878310824e2c082810b051a0cdc5a4864d03fe01e426c845b09b6121a477c1850ebe0c3c4ba8b0f11d3114c77548478bf617e448088ef0f731d7c187c0e30ce64592040d17906fa3f7c3328e51067245ac16f80870ea21d541878103159a02040c2875f09c64bac47388e9052e193422d8487108e1ee43d68e1891d317ec2fc8087007e230c47491b49ca345e48b582c3010e2cec25d8f5105be0c0472848f782de128a473c3bd077232e447b417594e60ce42fc8751253e05d41a788e682eb1d643a88755236a22cc0cf81a102e929ce1a7833b14e54aa619c8345163a4a7e14b833186624e6c19948f181b23aba477c8f111de46d2481c7510eaa0a5c0bac17505b9240648089030a6531be17e929b0cae31ba790cf21125d3f8e7f18b2ca44b29d41368a6ea3d30d1405748e991d223aa8f2c5e30e553ee62718fb8959b2b345815167897e2a52884c109068a049a0bac175066d14c614780fd0a624e2a86dc5ad0bdd41a60ce81a105ad38669cc80fc909712ec95784871082212a6f2c4e309134a541a58109091134669bb8cb891ff158c2ca48fb8cb213e23e9c89109f315f435143718c0a4d62161c0870c1a3d446f090e3010e0b0c3a5860d1ea237849f88e2f0eca12ec8b5917905be0c0419c8e1901c619cc86d818b21b10b0e581827112f906ae25a818b1bc9021e2ff837113062cec50883710bfe016c04390e31656063c0d58609166a0bbc1618b4301ca12bc07e87a30f4e212440292d1169a346453f90c70e724f62161c3710bfe016c04390e316561d540d5803f11f623fc8c682ef031e182459a809f0c0e432c58b80e3058612e407e42c387021d5459a85010f461e9c3c1880525a22d3468c8a7f02162d1423180f2810f17fc1b88a110bfe0dc45a581ab0c122cd404f8501007e23ec47f918d00b61d2c25d818b050e021c5a180e50ce213e43e98b4d162e3464834838514fe2cac3b382c30f16042c28484eb1689021e2ff8371050e06ac304803f11f623fc8c6805b0c0e1d5404350d394fe0d5c5a64087a1a62c5c0718385031612ec59a809f0a02021c93280f3169a1e8c2318d190f062d140858a7ea19b1d7c32a86a0835718242ff8371166a027c2f884a91422062c0d584bf1686114c1e580e5080e20be41787818f4e03ea0d5c5ff06e22d2c254805b031606ac5a180e50ce20a1c27c8b4d0fa641a43c050bd89ea1cba834cb4b050e45e48ba8e508fa7041c3c0c781165513e6072818b0ebe195498e428785be0bf49fc41ab831612a430485ff06e22cd404f803f00b6071412185f10eaa114c0438b4d09f22c5c175867301c649943d187eb105a06ac2038cef0fa61f8414387818ece436227cc4a90bfe23ec47f918d0c06181c3a8874b0eaa06bc83480f50ab62cac16e82df0ece1944406864114fe129c0c984f90f021cba043c75f0caa42f458b82eb0ce6021c93250bd835e41a407a855b16560b7416f929b06a20a3440287e70579146e07a90cd19710dc602d837121c64f5c02d837121c6146c25c93b49eb31d643184b1385de431a28dc05b06e2438c9eb874b23f61d2c7ac84f50a123d641b8803f0c0e180c02d90e3217a197427a87510e961cbc304941728361d5425f851b0d8e03641ba8ea505c64f9ca0a829705ad146e3a585f10eaa1b2c16f8305282a2c4c28d897912921da48634f59807e181c301805b06e2438c85e91091eb21af435d864106fe036474b8ea9054a3aea7acc05b06e2438c7ac93b506fe036432d8ec3229f0d4489bc35d14e944262ff8603007e17bc06c8634a1c7065495550e1a1c2284c25c8b3ca1c312f489b437186e24f5c1b890e327450dc6870805b0bfe041c8b5819522f20b7c1b89109226f12dc50751098bfe45e40ca805b020e45ac16f837121c712f4870d0e121c64f5a28dc285013e146c59450e581d64f62871d0e12746438c9da505da0ba206a871cfab0eca15f47f250e18bfe181c01f85950c12505c02d874b020e45ac0ca917905be0dc42be876521c2283450385010ce6022c44690e30e9617c4886917514124b3c50a50e381b23b9a870d179067245ac16f90e112ea25f407190daa1c344e47f28b10a18f063486350db8ce6436432c81850d422524447910d0fca4d744bb42c391220b0c327929ea1b319648b250d3835e03d48a090cd8c960b72865c1af060a156a863c34f2449) (ReplayFast.packedGroup 6 0x4a8c380828d051e136c36d898b1326046c19b8f8f0b6e49e2032c0810bfe033c032819900ca033c040827b1c1501962ff81750102033c9de861d00ca00fc1618287231a17fc3a8874b09ea09e44e993bd097a22844f0887f114f130428448a18ece09e417b88a123be2562450c35309be22a243fc66f02da4822032c5ff010212f43aa8c85007e0b0c143918d05ee22843038609048617c45e589bd26ea06ac0328bdd035e03d428d82dd07b60a5c421c017014e48a230ec74b23f61872382c0e50ce212ec17b90d88c3b17fc0ba80cf010227e49de4175819e020413d827d281605d430e91df12a11876040827b04fa26dc25d803f0bfe0b0c143918d0eca32143aa81850c3a23e417b864f0c820c3c975899d137206bc570461d810209ec13e89b709760bdc3b28609136a17c42e0857d08a2187443f889120ad05d604080cf04f609f40ba89c1007e17fc1618287231a436c13d827d136e171ca05874b09ee23fc95a857d098243c49c084dd137505d6040827d04f6033ca0589c112a250340c2835f0976195427192a3114a229c42187b7090e049c22d8109021626a44dd84eb0de1033e0ba80cf010200fc382874b0322457c16f91c9067244348ba85ff0c121d442f888e311c22994525894114ce28dc8c6850104ea1d7c36e89ff020e28bc3398d7113ee29849be8a5a8e0b1d2c0ba91c9067244348ba80cf0c1202042f8827d1dae250c49c8945126a041c3b285010b8e195c36e89331e221c020bac0cf0bfe02040ba8a6513ea25048bc916b030e09d4041833905be27fc0838a2f0e0a0d9451b8a53021219649ae8ac902451c162ff8175019e29945338657007e436c4bf808082eb033c3048081007e1d2c2f8827d1dae250c49c81070eca45e40ca850112660ce4339817506ca24d46b8893f09da143a0bac5ff21b625142e38943128a195c06c86651e09033e1c885ff02ea1c148bc81950672033c8ba800a819f17fc0ba870522d645e40ca8609180a14040408ac305be0ce41c889e7019e041c5d5800b01c60d948f48bc08e0b05d448b874b007e17fc8ba90db221a020413e870513d626c408385c7134a0a3c4ea86650cb6410454e8f04922f020413e81750bfe00fc382895b22f245ac083833905be269456f8365136204241478917112b038c0c280fd112a1e9410e87e505712b7e2ff90db13d6171c4f589d501b219947d9417582ea2b363a591fa82eb17fc0ba91ff13f1194e041865291e71d7c4794a0d843e08746e149f9807e436c040933912ff036433289299cbe087c782491389764362479c18511e312ec32a830e8577061498d42778cae056a0bac74b23f600fc2ff88ff02ea020413b917906ca45ac16f83390eca09f406c82bb097a172e07188f11226253c4aa938b0cb21fb43f2935c85770ce413e894d133e266c25e857d030a19640848f030d461c9444b8f010f6e08940914277807e17fc47f90db010209f406c86650b9623ca0bac765010209f413b86070c1200fc3aa8175020e24a446084bd0afa46348bc819522d60aec16f905d12d232e406c864b0c7e1ffa48bc4a909ea4d42489c8f1051e253a479c9d701b219942e386571e0923c60c280e30ce6436407e89ab0f460a3c56f48ed841a3c4a467d2a5220923363a8874b0e5a10a43974885843e081c737466f88c613c426b432781c64842161c2c3119a09e448942c384f609f44634287850e245c13c88ce850f09ec13e88c882eb067c0ce81a12031033e3828326810f0d3c2cf4081810e0204161805b21c6164c2fd85fd0e9617c43aa8f21191e05d425c897f11e6033c07286cb0cba2d2414382ef11090a1e57f8b2512f2114c0c5866e819f23cc16f830511da033c0c6828701fa19dc3d1884927b22c04478497f8e961d5425f8fe701e525ee3aa92b7034a03d49bb880d094d24061718b0c82eb0b0c2fd85f9007e05d485548f5a73a0f6a417c7250cd119be1e580e5097220bc90f42c3858602040438f511306438c33748f3965225fc1368b0491db2c944bc845311d923c64bd90e512fd23be0c4834f073123b657f8b2516523f2458648e99f5234b2143cafb04da25d2040c081010e0a1c79048c383120d5c4318c4f21990a1e04082c3142248cc04082c3142206548bc8a0f0bfa2834509874b125e036432c850f230223a2040c08701020a1c7f1469982161e0a143c081167a0b0c5a5808716121d2c8b5917905be0ce41439175221a2d3c590865b0dba1a6458c929913f11a66071935d051e0c643f1428781022a041618b4b21c217f459b8501010e036459e916b05be45e44fc898525322c6407191e916420d945a786650cea45e419c916b05be2d1a040c08105861a6491982868d33020491982c3010e230c34c48eb8a5214bc30548e78e7a21f48c848c3967612ec8b59175169a3f7c3af8f5113060c040c5830f162d22ce2bb862a9153061445441758bf617e4043803f118605d413688ea82eb17ec2fc8087007e230c8da826d11d90206040808702ea48944a44175810205d4186818501b23eac043803f191e12ec459876711ce19641a788ef11e20c3c74f84db09be18fc1ba86f11629239e333865911e122ce06c8fab159a17f4592897908a63a920bac18501b202047d58901159a021c01f87590ea21d541398c8f11e612ec47a876702ea3a7c1cc8375100a)) (q (ReplayFast.packedGroup 6 0x236271dc39105be0ce41b0836f073e38ea788c7670eca26f276bc26d16b139be13789889cb727d45178a67146e394633993ed02121b741479113111924565ae891516cd38ee532800b04e22a3c5ad891516c92d5614282710eca09dc5ba4abb97d62aec5cd499b86ba4eea2e5cb550eca172c4a6899f134e266c0c284e31f264422096c26f12a226dc4e0818509c60d747c9812c9b17362c5b84e37933209bc4f44e2f8326144225bc4b71475386625b8a1e9c1712e45c24de1896e24ea55dd2650ebe2aea6eecc0f097a32e26e1d02d2281362e142876522722d4a6b8c98d132a252c3b488bda18e058445e42bb84de1d944a882bb0d492f7631188c0879f26944ad89b101c60d141e749db97ba276c4c84bdd9ae209c41368bdc9ae32db41428b8893b726e413789da9a5b29041368a24981f303c6968be904da2e3a696d0fd2345303e60789e69a3328bc1388a1694cb29945128271128532e665c932f126e09bc4984cd3937a23bc4ac4cb9947e25041368a22981f43f44df4bc18ce6293a5d3d15f16fb05bc16d4b5593ce25644f4888f13452d262c785e10c552d1e832905107c2416218cc6dd06322232594c7590c2f032430b4b159c320b62586c07512fd2c1614487ff07d21efa580c76707312b7e81e82ab1f152b467ad9031055e4262564c57d0eca38da162c0e305892b0e333872a953f425c30a909494bb190414f49f7914227da45dc8bb17620d145534a5b855e3a6a527c767274128863a8822f066625fa05ec0bd19a527e60ee8d8a93ef2fac1ae8aa69343268425984bd0972303a4d0ca4f14aa12ac52e497f8b6e080a4b7c2a11b1525ae2a688fe92d3003c90749538ad60f5a45fc51d117d251e4f8835d1485231685388c4922f0cec1a78351153d242e11d824106ce080a47ac0e5218d238e0cf823a91c30d3c4779267025923062a588fe917f147c30548bd83120d3c4779267024522ee1a7833b15352286450826f11530d3c1a88a9091430d3c1a88ac4912b1d643a8874b0d3101ae19b837880d301ac034818090970334191829a903b01341ed480d8b6e07fa350c07503011a662b681c28ca7069c1264027804e009490b91b487f30c340ed8cb901ea203416e43df9faa3d6c1048f1885870bac479425fa0d2242a098c1eb0f6502d617e83f880cb019404080b5019e47fc09880b50102098c13289410bfa24e4280825f125a250c1c38065019e17c44a2875f22d64a6416f89330ce624ec361917b095213ac8668ba7127d04c603280b50102033c512893104fa288c8ff8131246627ba098ca2722f20ce4498818722f613ac1438a20819f3dfc1318279143502d60328081019e194c05a82c312de37742fe8131070e098c4e580a107be48cc4ad43dfa5322694071916b05be14040c286c322f612a427580fd13c61a643d1413180ca033c32980b505863774040896f132e2e4c8bc916b25320ce416f8b5b01c648cc5478b850d86020c27184a9026102d6040803f0ea21d2c1ef861d016a098c13089c11192231c3af91b5246625441af8185136e138c32a8fbb137613ac287816d09ae118c22d884b137102d604083df0c3a02d44c6899905fa48cc4a5898f07f312ec42340b581020f7c30e827916ea1d7c9198a8906be020c05a85c116ea3edc5b584e31c7502d69198a890bfa2da404f818b0be218ac2bb8453097a02d43cd87970f32207441687b107f210f41df83fb0856136c095465380ca02048ff83df0c3a1a8444a82790bfa2da43a582f7246613d454485090952194a44ac6a1010201948ff861d07be263417e818d0ece0d341cc88051122178c378862b0c9e12f42bb86a28d43020403291ff07be00fc13182610d411bc62f188f88d43231c46491b50d4248cc4a846a1823e17ec3aa8759112617f43a8874b09ea178c284934d0e62482426086410c7e0dd40b6816f066e23d4253461d8c3a265c13c8b728c3b098c13089be858702041618263070e45ac16f803f0c3a0c0435085fd097a1bc44e688d511ae269c05091b5112a48cc4ae489581c619cc4e685010ea21d540c280fd0f461fac4248783197a4394085828d13be2794231925e8de300fc04082c304c61a8430e84bd22d60c0416f9179067248cc1c3875f0bfa17c433280d90de219cc44793ed117622f44a98955111a46d428093410fd61f042608cbd0db60a344ab877f88c64e0a378c99f129a19d40c2828709d62682350d16b0c3a0c0404082c304c60b7c06780650e9627a44d18673097a223c9f68e5b111a44343f5877e8c3b0204161826304be45ac16f917900ca00fc7a988bf15a223048da92330cae1d7c19c837d128e061414392eb12d625a427584630de10b0e067806501020b0c30e923322d60b7c3508a9112962a143af818b0ce6038c3dcc91315151a862fe916b05be12f435087b9111f06143af887f8cae0c3a3dcc9990ca62df2350c98916aa194e22986528c3b45ac16f8b91132a2d643af818b0ce6038c4898b82858745ac180805a850f1b6c270810b0f7105d6722820d1cb9033e032808104fa09943068f511bc238bc8bc916b06720b7c1808989019e45d41b2894b1316042414781751129033e040826504fa18346f08f5122d60c044c480e30ce60b7c8bc87651332195c06786a102eb12ec4c740cf9332171c19c8751111a223c3f5887d058e) (ReplayFast.packedGroup 6 0x4cda3c1c8fd1972303c0468247067212f43c1887f173123f665c808d181e091c19c806511fa0da425e891501c60bac43f8531135123f60468f11128e12f433982eb18de223c4a84247811645e46078cb9011a0c34123917919720bac06c8dbb01623a923c1c75f0ce60bac637888f1f65091e8bc808d01c6303c17583850ea23c4448a890919a626f44ac8995100a20041a787ef259a348465e88fd048e1e0c1468105066524268bc8c0f011a12f48bc891505d619cc0718f1112260c9c402814b136d23ae4da89b6917b00d406180d690ff038c1759408811b02347db425f8536006412f43cf868a0d1c55543b1944e09b4521412d86ba0a1a045c12d0116486c032412d80ca026403288bd091204b44758065117a0f3c045807d22d645e4361917b06020d848c0842501b221fc99c83b090ff12a48bc833922d60b7c138887f196923ae03288bd079e01f4475916b0d8645ec16f83010952136c55489451256266c4a048eb9b1622f63a58065079e01f43a88cb9165222f4032874b079e2ca403e8751017a13d492385ed0a121cc447c84a90672193c48448bf91d622fc333412d80ca0264032812d091235c26c5c48900c935c6032874b079e04b403e8751197235c445ec4f5248e17b43988339097a0bdc0c588bd1f6637746c58bb09bbb062c1388b5f1b1704240988122912b0c3444a48bd85ee1d9c45e4d71997201943a583cf025a01f43a880bd09ea491c2f6873111f20ce432784bd121332e448a8f111ae224244de89511352042409187d30f652aee98c8abb17a924560c6818512a104b603283cf025a2ca448a916b22f20b7c180833906c21b0c2548cb504e2396a65ac9ef144e28647288a16922b2ca403283cf025a01f45e086c322d60c04032917906c221fc06c93390cca3baa43fc4a922f20ce40c5876504e22454548887f150924562548915111e266c2718b5697830b7c8b54b2980ca0f3c096807d197212f417b818b165227dc5aa875f117a2e567d9828717c613ac06c86650cea2f52594c2f716512d565cc826d17212ca62be8b54957709b45c1412d80ca0f3c096916b22f20c041b086c309522aa44a0892b1266251449a87650cae0a3c94a8cb51c692aa6032917906c245e419c916b05be172a096c065079e01f465c80bd097a04b2510ca21136d04b665c8f111ae2242409689bc92134d844844a2193a626d6137898e879f303c1e7848986de45e21e7cc0f14ca01f41e7916b22f20c0471d84a90d850f3e4ad89eb030a45ac8bc82df06020d844d283cf136212a4147935109b612224a6c2f71485251e71b89c0912b078c0238894917b0a1413688bd1519023604682851dad24261378cd312b22024863834f0f6e4f42469c90911a523060f1888d80664d2a3e0caa904da2a3a25bcb9304da2fb2045c1e122d6022a15dc27116b5097e0568b28829723bc09bc26f1295022e0f0875501164adc7de40e981a211b205ec0bd137e0bdc49b40bd85de0bc44a1409197ae199415d8bec811b3e3c5cd408b8ac61d2c05e808b095202342848e2f01d213d404840e981d212f425b40e9895217f43aa8d2d11b612cc8a28033275a23145ef409184da024425e8e1881233d44696408d811a12f46f0408d928612e44ea408b817a17f42c7862300ca1d443a5808b09ea143c395816d0122025c998842b26f61a9c06f408b8f82158c0f08a31017a163c09b814b0bfa17e4311857700ca1d2c3aa8abb011a2aec2fe807d012e097c50d8a43147227c44a38a290ebe114c339808b208645c411780e88f83078451880bd026e052c05e85fd0bf2188c2b180650e961d5455d808d0aee3df45ca414b8bfa19940a5826d179a2fb45eb84530577196c835414b8cca2dec5c98fb508a641aa09bc0bd0bfa28c4032874b0be20aec09b899d126e27044da83850ce61d7c447850127da254444691850f821b6c4dd41378e96019405e85fd057617e431185630aee1d5455d88c1011b024c04681931c5e48e40a58137098208e40cf9307144244643ea84a7103a4a5a460cf7f26c225345e042bb946226fc4a189a513d6038c3b190c70132256a05eca310aee019465c896b118223e46ee8c0f017a362c4de899d131a19cc07180990575362e6c58e6e9f672a9c703c27115112e665f5827116e92e562bb826d031e38644f78a17144e0d5c457c67305d2293a12fc18b0bfa1d54703875f115e44e412f8b95173246d422992c901ae3a92703c18b173e2dd47038bce9efb12f41368fb305fa362c54283571ef93ece17e8d8b16b93d461368a8f16b62e4c17380e30ec60d5c7059400978324dc7d48bc1126525367d984bd1b16269c4a683571ea1362e0c6876701c64c6c8334abb803a3ef205ec0bd097a3f246c5827115753f2625e828504da1d9c89c8b58817b0bf41758f8f01793ef6019805492f7158c2c785f90bfa25ea7dbc99d1cdf39bc4d14fa99f524c047d9c2fd05d626727d4c9bf12860b9c4d24f8f84e22d4a703d265013a114c7034f8b8cae19644eb4f7f86a20d3c4ae4f7d831e1d9c1368b01149e2014339889116ba3ef45ab4f5192321d9c0c68b01149e20143398891133e3ef44d34f21937e250c4ad89eb108e275248dc26d031e2c044f78357144d242648d826d121124664ce89c1136e23cc4a8490782da143a46dc91904da241a46cc8db04da))) (q (q (ReplayFast.packedGroup 6 0x34b446c865306f222543c18533049a179c11e424d87620f3436e838307f2027c280875f096e17c43aa81e512fe48ec00b87fb0fea1fdc9bb87df100221ac33886730f66286c51e8a29049a069c28d47b385e2246a3c1c5e10481194e00580650bce1f4c04883871a5a0ec43af88d9001617f41fc85fb0bf2022c03285f111c614cc31585770ca60a5c3c1826d08a6195c3dc8a3d07961ecc96247b98eaa25ec07a89f88f070ec450d8e1905e2246c32b877f989e1a8a329cd2d076217f41fc830d1462114c32b866520d5173662793ec896f27c413689ee87f328741368a38879b28cc1368a18870f024400585fd00ca17c449589311286251449c83870a020f3494c917912660d843dc8934879b02444958945126e0d5c9b08943017a4b444028803112221f46f093ed0e7a4644143c4e3127509de25e926484bf0a6c00f825e8123002c03285e700ca02448bc8361011606ae11d914512fd0246048800b04ee1f042fe85fb0bf21d541438aab15420bdc32b81ab154a1f4c06c86651d5e4eb41fc428785fa09b4548929b03d712f40f5880484ef1d2c4a8895b12ba02f47bf929b0ece2014401889110fa09dc2e085cd079a136c254850884ef4a6c40288910cae12f445986a28123024417b800b012212f403282870ebe486c2bb8276863301940458240850f002c0488287063217ec2fc85fd15ea25345ba8bcf0be21d5425e8453035603fc5f087a3105a03643328bd9243e19641e483f91d5d0c6617e826d0ece0c645c342878122061400585fb0bf2022c05e84b70ca61d7c3e9877f118e23242998657050e4bac4dd89b908c62464332878327060a5c1bc477f896e02f403280b511961dfc2f388e28eff061443188050fce02d43af85fb0bf214cc32b8247057a0a1c14689cf0cca1dfc4e84895833e08da3e9caf50015194e25b80bd0122061400585fd0bf617e446a89c111ae26644e68767160202841238805101220044ef87e70f6e1f6c32985330cca3e2c4eb82bd010e0a343bf89e48f073e2c3c146538016022c03285f10eaa163c2f08895048208ec07a837903ca0c8432982dc896f3dfc070c35d1381024600580650e961d5446988bf11b6024416f8a3101c20de45a491b5052e069416c816f09821442070c8d100150246032800b0bfa1f4c45f84531246236c25b88d3030a23441bc8b49236a03843b1809081c322fc46d88d3001601942fe87d308a62d248da88d106f2248c0c288e701232dcc048829701c20a5c1c385010ea217c43aa902f01f204143d183370fb620b40f28407049a0f241e581a70a362f7a070c0650eaa038416c89f924350246186809091cf22fc1368e0b0ca12346045924500c922fe05e800b096e26fc1ab876311a2234c0c280650e961d541cc88090f6e2d248da88e713ba22fc288850909b6049c0b7810b0946118c4f148e781ca431c25789d4917f12a479047d393962dec1368bcc896f12dc4f547b98dba1d7c339828f10d61fdc94a47b3a7aa487a3c1c0d90cca3b0a0adc57d02b5002e566800a8b97064c9214131937609bc4c9400b801604c40a5c30122d504c60328c0f1972052c2e582f70f661ee47d98bd5097617b447c9247176204c426f878317c504c60c5813122111ee63d98cb9181e052c17b876704da2a3418c8b828f6732e4607814b00ca172c17b828504e23ecc06c9319097619642f688f909ea1ecc26f878316dd1ece3b28efd0c2a056a2e5ccb90296062c60785cb16aa27dc5ca826d151a02d45c145cb9972303c0c5828504e22e647d9835d050e2dbc06c866511e64c622cfc4e3024d14c622b91dc829732e46078f11017a052c4de895913a60c6625d8650848f12d447a414b80ca0c6405e8cb9122a303c1238531029626dc2e587b30b3e26ec2f688f90f074d5c45f45cb8cb212ec3e9414b997202f46078f11029609bc4028891131e12ec47d4531848e01941a78345248e26a218cccb9181e251c05e8319137a256405a89d28633195c48a8f11048e0d7418c85311f26049c0b085cb01fa459447387a48b9712ec4db453189c626da18cc247016a23aa123c13712a1002e03285f1048e0ce43c1836106de0c6400585cb1a320e1433982e50f7227d451b8a67051e1b743af85308f730b9413889ef143232d4513828f0dba12a494a93510fea136c56945cb8316172c3dc8a93175a0a1c5d480d90cca2e8c479c4eb0ce91ee60c58271150a2d445ae82f702122d5c2718f93024d172e2f8838505d619cc2e587b9158a2a6c3af828f0dba32f43f687ef0fee21a40b2831a8f730bac15d8bc311e62ee215dc0e305d60aea2e5c0e30ce60bac0c5876504e21ee413882eb0316172c479888f09524d4426d8f93024e04245b045cb81c60bac5b382bb851e04248f48cbd0e7e339c3f6400b94ca002c15d8baa80170e442e58271032a002a2e5c0e305c62d945478b93051e4a548f487f90e863eba18cc5f1280a23f418c8941126624ac49a89450eca0e14339828f0dba14c694a87f90fee1fbc435816927150c6647e94050632036433285cb133e12a49a0431991fa12f407188fd0ce65014298894b12ba253c9f6828f063114c6447818501c614c44d948fd94ca26944ad89b113d606141478de513a91e0e123833900ca303c65c808d11fa1e0c1b484bd0316038c175887f01fa1e8c3f58cbd051e) (ReplayFast.packedGroup 6 0x4b5401884931b3e11ec31b83c313ef46941da43c78a0213f42d383c69237018c20147458e8a324a3e4c7c922992176895885c8e8b2fa46ae874519ae36ba3a2c74517d24b7c6ae47458e8a360c5f48d5d0a0213f42a98cc71b62169c1e3912b10ee246c688474597d2357420b8744907b031c014474598a620f42058db11b562fa46ae803d19ae36bc3098745095245ec3a1850102be05a439d89f7247247ec5e58a4b0eea3014559c2fd22c927de88d80d70186135c06f87470ea2189c5598bf309c6301a3a2c509270e142c3a3911b0e8920f65f48d5d0836314c6d8803d0a0213f466b8daf0c2631bc5ff9233107a27da637cc531b622fa46ae8cd71b5e184c27e84ff196a31bc60f4cb597d2357466b8daf007a32d41ea8054996b0fa46ba4c818ef21422637c77922d1314e5f484191ab92fa601a83e1249635d25f1c771074d2f7e2a48c80979b197432f837097670e34340875a975712f489c4ba983164a825a4c05116912e662c685870a652e563bc85fd0a1e05c42274a6d94da08741038df896ab393c1578e8e969315cc1ed4b298ffe0fac3df4b0d8d0e129257cc32917652b662ff913115b2095a57ad25305392bc612b8259014e0702577c6470c861d6a573c6830eb6191c2534add8bfe1dec569862e95b3028c1004ad3a6f245aa566d1990ace20740289130958b18f431d875a9587076c02d4aa98dce0cda552c27f031e114c05c424b8142092a246c54b0b29046625780fd02321232550c67d0cf614ca54dc39d02ce20143d381009527063c173927524c92a461e4843e946f063c51b4a65867245e251ed06d20f211ec8284a3982f6113a51bd1f1017128ce14283f8944317f44b6c7790c5d04060c5810092c71d04310449b8936013c1ee46518cfe12920ebc2ef0ca107464b18add12da09b457341cb957628820e4c1cb0392075c0e88f06945316c420a4a1d8ade1d6a4fcd38d0b29278628f852f13c127de4f384150a3e16c488e843493eb1df495949cf95e2273a4f3c43125f610b24b1c963050a09bc4b0496395b209c44b14953a4fe096c304895293c31b8c56149dda59600a48e2804704b5273e577865b15f1272e0e381d31f4526fe1a38351175d26e60c7839a936b063c3b4931f073512de3b284b69227244c77349b18a52199a4d6c54d0b2a14a497849a58aa24c542f7499b8c7e119a4c9c5290b2925f68ef866492f725f44bd8981850a09e459d497d92fa26da4bfc9e704f22d2a4bec9d304f625f24bdcb27281a2f524b4cb2d28162fa2465c8cb1d011f76294881c86e7147429385ee80af015c0218049089d072e7fa81cb1e4901361ee804d08990cf667b933b1a1509261a887631a624a6a0aec5af0bdd04c6372813123fe26ea098c6e502ba2604098895701321b940ae898102620dcc4ab41318dca0e4412489e1026205744c086e7135a1b5419f818923ea042440488010f6e1fd418e81e5250e048a130cff91fed079e0f3862884931d443a3862c83cf16342c3916282bb1b944c986e7135a1d443a386d502ba18b44f0415d84c20cf40f387690bea1f74124815d02c6478a3eec7dd0fb61fdc400831d02b247ca4aec5890b1e458a4adc7750a21253e2c9894d8ee618ba491c5670b31246e2d3821f199924662b1932c922b048473b49139d8e0f9476a451b8772146a484cf331e5a0fa479545f99f5a17e482983e120b523466ed88d090d7152443548fd828e314a47dc18b12291b5e37286d691f31a0486548f585d632f22fbc5f7243d06ee2a181ba8ab71a2c2ad41bf8ae606fa265c5010995160622b858091e7385c70883e51c1d23ae02493dc83933e7c0e48f328fbf188c3ef41cb83963e7228dc56b0a650cae195851a91a3441c468910b04223812465ce7909023a22195d0f7065637341098dea865708ac465411d823a42841f590ac823b0fc41f190c880eb01d419580cd0239239e84d83ef2109238e024937691b70f8c1f883ed219122b645691c108e63bca46cd1930859235e1f083ef211d23568f083949023139442f881091a7397c23d8e54879b0f3474448d1a20e084c88548cb843208b478948c9831a345a463c47f08ea3bba45fc319165522ce2a28f9691433a84757847b1d4d225629e90f290d7150429d8f948ff714f42a1854921851f7e2b187d38a9616623e0c44122c11ee6115920081d3192c07447b39f12087c71c821d1f111dfe796822b1bfd17ee3bf85fa8f07376c04043b18f060ec480283e1201d1e0e800900907ca40523bfd0f51f8e083c79a4653842a43dc7e345fb9f823fec1098f268bf33eb41f783e920951796175830e8bc3388c1158f628a3738947ec82111ec90c6618c8a7f067a2a6a25bc57d0c411246777847b1d990fe63b4839c879b44cc73f43b187d20fbc7ff4387a3ce47ca18cc353067e2c7a12fc2112821093636d810b09c212420d5c551269103de01188a106ba3eca048d38b02c20c6a011cb55050a2e62005c00b2466008a045c6570efe4a6a011c02301221f4c045800b00ca17942fc8969223a13d421a409180ca002c01185e506d20c62011c00b00ca179c005809122f201941b0808b0356019404588e3001617f494c917906c2065412f87590d86199411d8b0d12fe01c400b801f004606049c1849501ed06ae2f081aa81230e1c048800b0bfa17ec2fc808b00ca)) (q (ReplayFast.packedGroup 6 0x30a422b89e298ef19643a24c63895213f46314c6f80ee45ec62d84a90012017c3a284fd1862318e60a8a510a062f4a62ecd6f07c2355262dc077097e11ba618cda70906292e6aa92df1911079e3b985e303ce1caa45ecda71033164c02d446f895200243a2850109fa057c0b484ff17ee11bc60f8b950bfa1de41e4850f02e6296460580fb0f52207c1fa847b0906366c2accaef08cd140e17e8c0488df13f427f855880ef13f427f8077083a13ac281846f183e156622b89d888df13f427f8501226a2fda1e8cd5908f6367a03bc41700ee10746ac841f189a11bc0048d5500be140427f84bf0b2a16742ac85670ad207146a18cd100820f4440c8ca50f9a06ea237c0770012105c6aa805f097e11bc2cd88bd0bfe002c67c48bd8a0649ea237c58900b502ee47f85950ace113a03bc4eb08de002402f8505017605dc03b8415097e0f8445e844f18b235ba45ec4fd0e8a13ac25f846f0a0a02ec03b84f7083a1054254800900be124c1e988bd186e294460a8a4b180a165417e929117a522f623d88bd18fd30163a1815f02d21cec89d44458eaa110425340bb89d611bc602849501761054007807309ee446c61881808177301424980bb02fe1d6422740bb89d6301424a8181088a02a42818aef017611b2602cc37180931662fe88fe987b12642218180986f13dc06c4c058e8a151420f8c7f08f604fc3c48813078600bc61e4be98a0213f45f84a4b801232223e4c7c90c6e446406b84a7018a159c32685328f93004c01280d68c6f1594341853288df10443a2850109fa103425f84f517e20f16600865518050026525863707de00240448c4c8013292c31b87c90e8a11bc1f78ca507de012463a80090789292e31b889d806e492a31bc3ef00be0fa41db8d4288df18dc23783ef1ab111be31b846f07de0fa40448d42878b0f146a6446f8c6e11bc1f78c4d1a8e1e3444e882a90bf0fa46a1446f87de1d1431b87c910be31341f48d4308de353409f883f113b1f345f48ca488df012424992f31a3a14a420580bb08dd217e20e83ef1aa211e463a8d4d07d2350c8cf852925e5217601a924a8f9318dc1f983ef1a9d18de02f83b68b5700ec88e45358eea1422292c5b10a6513a62bb862e8767140427e80670b560eca1e2c04925e6124c294919b0177004402a405f8e8a147402f854f0aa602ec6d683e907e635cc6d292f31b3e154c661854f1b5a0f146d48425082e318c6c0878d10561f3499e8d0e878b13f423c813f1076217c273811f01b2323205dc54f09d232fc2a985210a3e14d41e280bb082e369c2728d9d25c6322205dcd7f0b4e0f1c413912b0f1221dc5258d3d017636742928da708621be489682050426322467691ab23f24d3a292cc37180902ee27e84ff0c6e13942308da701764c8c64444e98a6a0fa41f9861309d214941e287c9249635823e4c3c70b92209c3c4865b027d1496309851f0a6a14743e4885d113a0f1c2e4912b0df221dc292915b084a31449798c5a913b35f49798d608b93169c1e3889d0b9114966b6852525a921763098d7b1ace169c1e393ad22561cd443b915b22b2172462c820504261be4212934519d5148e1e3885d093513a61f983e90836148c28e87c90a4214d41e2841709d11f266548cb725e632ca274c7c9275a102c27447c998de359a274d2d50a4a13a46cc91ab190513a637c804909fa124c62c822b005a1f2443084e9023e036463f45259b36124c6d0452388360fa429285230a6a147427e84ff0c6e0f14272841718ba32ec6b6822b005a01249d687c9081e1e2463b8028992319fc3644c7781761182629c443103930de15b8c89029234f2602d11b19112fa699e8cf8949708a4893491b8cb6324202fc05f0e891e3628084fd1235126e27e8c52827f13f427f86370769017e29a851d09fa13fc02f813f07de0fb41f08da31ade012496a849317d2367209fc05f1aaa0fa46a1804900d3015401a8c7480bf152c09f8d59194a017c6a183e71a9e01a43e187cb0f8e44ac41b8879078e351c6028c4d1496126c22b85cf0df21e3224dc501093530162808c050937126c22c4c05816233e2034c54b1ab232940348c4d037616fe0e2805a80d3152c6ac8c350a4a148c290803318ea16fc6a884e51a9a031c88d919b027604bc24a806924ed139627e84ff0c6e11e4272935f076916fe0a380d889cb13f437c847909c9017e09f8c75027e017c2df8d4c8f1b107c6a845bf8a963564652804900123ef4626408980923ef2042c06f0051002601a863709fa13fc115802d180a1f0c3e588390f26118400480bb0f1a022202fc54b027e356465285250a4614d40248c75006a031c014805f1f7a3134115802d180a33943e587c71a8e1e4c43c8079010a338c22b85be980b00d48a581ba9497087c67c44d180da00a224dc61919f104fe29285230a4214d428e83ed07c2292c6028d69186e32dc9df8049006227dc6cc849b18ee0f0c2418c832356368401a80c709a200a40528181027e446a63bc0490a4a148c407912b078e35f46418035018e103c01449f789fa13fc4fb4c0589fa13fc6028ca9006231bc6b389f788f618dc4fb885898df4b9463b4c538df21392602c51d25aa01242498c05232a31fa602c0490a6a13f427f8be988f618dc1da878910260f0c01580549497152c29a851d09fa13fc6b98cc31b4a) (q (ReplayFast.packedGroup 6 0x367405f8461107620941e383b30f1a36b467691c318c101de004935707ea1d5403b863f2832128a03bc755214e1804004884f07aa01dc2aa911d0026146a03bc00908c601dc1b843f58012113422783bd07a60f541e8846300ee0eec1fa4463802601521e8c3bb0aaa447400983f4878b0eec2a88524877b2b1431f863b02fa128a03bc54d00bf017c6a783f31aa9017e1f783ed1b45002603b800910620024275805f00ee002423187790e8e1d14280850b02da13641e28bf308ae270a02fc07700120f443a4846300be4474275800d0a1605bc25283bd07b50f46004850109fe0f44237877526ae2fea237c077106200221e8c00900ee1d1428084ff07a2140c32a846f0a1214442768171221e2ff2237c7450a061954004850109fe1dbc23745038a0213fc5f78463a6ae00221e8c00900ee1d2c41843c5878a120423f84751aa213346a643c59a9e11ec2418d99099a3682079c4630d0603ca1dec05f0ace0edc1de41d783ae353c1f08d6883af0f9c1f68d4281970bac5d5400980ee13f40b2815f02d213fc361856301962f6c61180091842256c0c98a59157e302c25c8357240e167a004c4ff09fa032c03b86c317b600243788a588197158c06580770012017c3a286e90a060ee437683c507a61bec0eb859525821de42fe816f0326142422684a3081a103c20b874f0c6e0f4400987c88ddb256c33f88f68dd31bb437446fda4620e62374c0770196128c0b785110ef21d2c4ad850b02f6127c2b1805f0e8a1ba41e9844d0b2a105c1de46ed80ee140427e87490eaa14440b886ed089a2fc2376c07701961d24288816f09420ee4343867f0d06158c02f86ed0e891bc617e84bd18091bb627e86e9123e0fd22b1c0770a0f1dbc27a85088a071b0c28084fd0a0e05bc0b884a50ca21d542278bf11792300452484bb0a05141e4ad85110e921d2c3b784a514721ba21dec0770012368c1f68d54819701dc3a284fd019614243ba86f081971bec03b805f0a0213f427b80cb0a2205cc28383bd14922fc425c8c830a5700d488d43bd8bfa0ef2283c50700ee032c27a84f709fa13fc208852b183e19fc95f93790d9114ae03b86c309fa13fc22b89e513b226ec4ab893f0cfe12e495f82df108d141e03b80cb0a2205cc27a86fb00be1d1427e86e90ac6115c1de85fd0dd90ef61de8aef089e1134233846d07a610340128532819713d437d80770012017c3a284fd0e961d343ba85070ef21ba42b180cb089e113422b846907a6304c2ca852a8df701dc3a284fd02e2256c28886f18ef21dbc2b184570ddb304c614865518551ba628084fd078a2fc22b1c9d113c619544f2452b9862368c20b84811aa90fd6206853287a331fc23d8c7483af367423d8a4a824b1124225875502f6129a03bc0770a0213fc09283f507a2075c9ab8bee87a30f4428084ff08df4d5c5fe41d783ae1dd41fa9185024a01dc254800900be1d1428084ff08de05b40b781710a0a065426c84d518621d3c3a8846b0d8e113416c8a47155e2f1c5d082e7108d11be1fa81d70eea21321fac1250e8a13f427f8c0b08de13d432d8c2287a31dbc37441d7824a1d140eb84eb09fa13fc61084f51816195461141d7824a11bc03b935522f6049425480090a0213fc5fd86fd178d049603b84a90012017c3a28501097e075c3788563024a30c41e883c507ea14ac2ca852711ba31ba1fac745097e075c02f8009095201dc3788563024a30c41e883c50a0248e43bc850f02da1fa426c84d50dda124c46e8ab51812138c1db8d5107c235b21e8c44d089205c41e9850f0ef21652092c5630e8a017c00484a900ee12fc0eb86f109b613ac27b83c508920f242498c7700121d1427e816502be05a46168a631582278c22b8c2901f61e943d487b1103e167c09283f50df6462c1df85e707a1158e3a2805f001212a403b84bf03ae1bc427e8563186213ac1e285fd18ee32321e2c50109fa0f122b1c50109fa23fc5ee85630c1a17f42ff859b00163404687853f0b92195437c8c0109d63422378c4f5241245ec6188171172a1bc462c844c8de3140427e8c011492140c5e446e989da241c36b41d783ae12fc3a284fd09d613d460a8657182d10464e884571825079e37486ed0a65075e25f80090a0245ec63181d726ae2fd20ebc009095212fc8bd8c630a024d5c5f2407780ee002402f87450a0213fc0eb840b0822079c6188bee83cf140427f841103ae102c004807703ce1bc45fd917b178e12a437ec503148d1bc627f8501138a115c45e8bf883cf13fc28081d70816104448e80770776002402f87450dfa1dd45f79185138a2abc22b84e317f22ff437881e68dfb13fc280917b178e12a43a1815f17f62e545238bfd05fa1bf4527441183ae102c03b805f0e8a14042088c5b097e2e545fa8c6f8cb6302262dc41103ae102c03b800900be1d1428084bf18622fd2208c1d7081601dc254800900be1d14280841122f630c45f2441183ae102c2088077077612a4004850122f623745f2cbc50a06291246ec05f0d1e2e548bd80090e8a140432a88dd0a062f3a5cad2090ede1b940b991e513f123762808a4d11ba48243b786e50c6e05cc3ad86f113f1075e03b84a900121d1427e846f18b645ec6378c6303ae196453141d7a2f6017c28084fd0e7631dc6008be5172a0f4c2ca923903ae2b025cacb95191b) (ReplayFast.packedGroup 6 0xb49e587ca8583328c64382c11a651116048838b088a464c667842e888b02446ab8cf707160e341c78ce107a2083457e8afb18e62a741478d12812333dc1c5838f071202442228c9519c20f441048aff06762bf2222cca301220e2c1c7844519c216cc101801f19360e2c1c6829a888b328c19c81e5046e0b0603e8c9c812333dc699840107a2338403d838d071e0e2422280911946071c1038ac715fe2bec0f08d2305ce2812048c40100f61d640bf8205046a312c65182c1265200b404880411a8211349df444599ee34cc6a98445040a08d46258ca3005a4cf43e587930bda312c994838b07124cfc1bc44459a66328c61d8d5b18e60e2c1c68a9d261910061188c9485834c0c651807b071e33dc1e881c70582348c6a481e101622582048cce100f60f440e3809085834c0c1e8838d071e352416084010162262417389308803108462542c180f60e341c7838916a6263416080b10546344a1fac75902fe11321e8c07b048a33820ebc6bb23d905a648a8db682cb0b8c046415f8ec60bc443188051f62200a048c0910a2a144c098c7d703d9024679d80910f86145c89481ec8123100479d407785ca0a3c36e865700ee1f8c9ae40778fd61fd4048405f871e181c3ad4057a36a18ba004c4ff0e7605a40af816509fa140439f87430012193c02b805f095201dc5fb8be9097e292460081311562075c16f82fd179245ec22283a90e4e300a098c50100ee015c27e805f09fe2fdc25f897d001101de1e8813100be12fc03b413180be0f4425f80090dca48240b6866f078a124c33392f10aaa04c21e8c4eb22f6017c25480570a0205a439d84ff178e13043ba91fb148e2c4c55740698ace0f5a02fc00900be01a427584110aaa142c284816d0eea33641fa40698012015c39f850109fa05940af873b00d22fc43618bc90c9e13d427b8c0307a22ac2034c50100ae13f43618bc90012193c39f815f0e764e1c2848a4915621dd43bc876f138e30045ff8c03050a0bf41ab839d00d24482208c76f09da14221fac4d70e8e14221e2c4ed01bd0216019808483af12ec8b2405f80ae017c9df81d6824b157c38140d783be1672034c0090c9e1d0c0af873b0c26186406b405780ae1dbc3ba807680af04942238069001213f402b84bf26ae13d4208846307120fd202bd357088e14440b78069001213f420885fd09ea0ef41e280570cc1118e27e84bf182a294425480090c9e1d0c0af81690e762acc5e94447824a142425f84a922f601a4004864f0e8613f40af81690e764d5c5e98a5115663052092c06909fa13fc9ab8c0a80d30494034868f114e13d4223444b85d2230a223c009024a1a3c33244459f72459419c82df07510fd62fe8ac5078a19821eac2ef11c104969ab812487a30d5c7dc43bb8ace4b52092c06909fa13fc6108a5909720eec71789d908ae04946418c1f0b2646a21ddc4fd00d213fc00486bb13b2049603480090c9e1cfc27e816502be1cec27f8457183e47ec2fe8627157e178c61185e71f720d7c5a04069801213f4034817102fe4d5c0928511097e143c4f1845709ea30a42fe8ac5262e0eec33040578cfe0024251846d002237c42fe805f0b26015a1e2c5510777153431341258d1e01a40b880090a1e0eec1e28555082e13d466c8124878b0eec03481710a1e136c28884a90d1e02a40bf817b0012193c3a1873b07a215dc34e8897108a0f141f093711f7a4de42ad8c511a4e33f48af80b11f510f162a6864f090a116c02a84a7024a004c3a7863b0d0e0f1489a89f887a304c41ddc06902e21444287868f015205fc00484470886125c562875b262e1c3433085551f7a10ba06bc39d189e1a7a03bc665001101a69ab813300ee00241fa80d7089a112c30085fd0772124c1ea80690aaa4474009853280d3002425f896b00d235546ce84771912369c01a850523f63d6206bc3bb07ea04cc03b800907a2035c2368493004a113c1b8854d0261035e00483f502660f4406b41338c0a0f4c22740d780ee12fc099844f07a6035a099c0090bfa11044b5813198ba0fbc42f40d780ee0fd425f8009089e04c41c6813325e2035c6aa4133889e0f540344131889e0f54098806987de01a2098c077089e125c1fa84bf0952002427e873b026630d46aa81310eb504ce03b844f092e0fd425f84a9001213f439d84450eb604c406bcd9d08ee32246d380350a0a30f4892813301ad04c62dc83bb0a9a16548d786610a6647fc8ea870b0262241446f890d121e09b4549444582e630e4287854d0b2a4c5c89a43f580ee0fd425f8009088a118c2378ac488c713f42fe8c8c888b1cec0b4815f09fa1d0c004863f0c8212a4327846f158a17f4220844512d605bc287846322ca29842be841718b9118e17b846288df0e241c692f7146230ca231c2df034a0b9451643f580ee1cd422685fd0012148448c83f50c6613f42818925124e12fc61483ef0af615e423192dd1a8e169c3de83c688c70024290891907ea0fbc231846e87eb002431f86410c660fd2231c0090a42246428184fd185218fc320863307de160c96e8af31a2a002c2314503801218fc320863307ea184c1f7861b08de4b7468a846388c613f427f8d471a9a313405f846122461e32231c4fd09fe118c2138d471a9a338c05f846122460eca237d2dd1ab1118e8e18d0e87eb13f427f8d7f1a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc68343cf86760f3a13bc2eb04ed021e0c4808695af0b9c96644f3886a13cc20a4ad59bce083c6e44ac984da0e72563c4f50e652b063b79248957f13845ce4ab5801234e2559c02f1991271e18389c6937704244dd401d831e0072558c7e3098114c625e853093730d044dc48ed91da3d92557cdcd04163c4a384c207043a37aa281c50310750b1e3d888030729068e0d182c68e0f1c2439b870692430f2c490401b8026006c02a4a9f860e016a54ec56903be469a549c49324fd298e199832f0b764d12530c6ab0d6e1d6a52fc7550e961b22456d1c1115a3bea049c17102ee053c0a8809306ed0e5e3b18d31072d29667f48ffc8903005437586ef173111d62408475216911c623f847d08e242da0b4c1691d05074642681d094af4d841ca48ff8ed2357a140c28111fd007698f8a32802b007400a805494a30d7436d89ba949708bc57c4a4983be1662523c68105b5032e3b2857d019528ee7228e6b055e39c22c0cdcb1f7e3c941088dfa85070a0c2c04a398ef218b251ac34b237928be3ba850c8ff33ebc3fc4a2d88e23b22268c4d1090211cc83849ff87e642924fec24104760d8410146218ed209bc31049f38312042c09349e58db61d8c38149e393c637cc10e8fc493c7081c1088e0093b31a0416b49d1a11a0f9484d49cb9f960f841f790d088c313fc27e8460898b152426249c78eee0e9a41ec5491e75072641e81c8915b12a445647c9888e1efc1f287fe8f7b1f243de49c583224aaa2bfc7650afe2ea24ddc65b1f71037e87490b908f643ba066d1eb205a033406f44678c8e119a37fc57d031a0bf43518ac911321bfc405886292ff195c536427f94ea09fc4a442fb85fe0bec5214971a4fe0eb468e49698dca11b24b1c2890ffe0fbc223496192c20adc3de49619cbe0ab472448e791ce424a38ec71d0e221d6a4acc23106fd243e2a8890e92af3614219492d8c5a18bc2b391ba924f15bc34592d4924b15bc33f92d4908b16ec1948202907b20f47868844923f133c37948f78b5a16bc3ad485f90be0eaa140c8f705060a0449b491d9df6395c1578e968bb717ac2ed8532922b27a413f8bea921f463429985b304b123fe47f89fe8da31dac368490d8a3e4c52483caf907421d6a482c95904da2a32068c0d12281237e3ba8e2e87730ee417188de91ff250413f8a3e91ef24b44fd828513fd21ae07788a68ff71d543a586d08a6f1fec4358f710a6e3dba470c65d0cbe14ca28dc7770a35237e1708a3e91bb0b8c5ad48c392d225fca05939e917b0d745da48b39ff22a7a268d04f08ea41521dcca2f05de2e6a003c20d000d07b60cf8049077200cc2684007848a16a49b6800703d905960b28cb8915721e42e748a78cfe128a133c8a704d2099c4db48a796d609fc4c748818416220244bc25b2262222e01f90da910300bc432481f8b66207a432c0b12609213e11891b0909b2194427884c90bf05c412d484f84d2099c4de484d932a09fc5b84845907a3c240e78f4e907b07544e5483b8bfe002a418c24100da08e203bc077147520963a487550c5d207e99581fd00e2096a403d02d03491fae2d98233269d194e2f1876d2395085e19c82171156194a3f4c3390fd2086c9d247e991163cd41138e048fc71a2c57044cd899a03a23ecc7d903dd16362c68aa08faf14a429085948f930abc15b8e8c8f7b3b0c1558e9c8f7706bc12d477b8a3e14bc33447458e8a25c41428aea8e8b0a0414189c08007084c2a181c7048a18640014743848a4e3a39fc917079e2a5a39dc48327251bee26692d68de313dc0a746e98d0a1d6a352c5290a42166a350c36f249d1a763bc85e70c5919be07a868b034a0b740d783108c77449406d4605806a20f2300c765100a201c44888810b4f258c3524385870a038c3dd41e9831e0a1404f81e926a501de03b8a55032a16fc95589fc83471cf418d4077a3fe295c8bd807709d6294203bd17b09b6068c4f98077141e0d7c3af893b0106061c08586db0cae04922cfc77b074d01de02d916b060228ac8bc833906de0d8403b8a568b070dcc8c1407780ee28d22bdc36122f1068e0d18a550eee47ea2bcc51d0a5219a213ac4f726a1068e4fa8a0f0d1e45d452b86650cae0d6c0d18a2b0ac628d41b1925114a63ff413e893a834745ac4fa8a0f22ea295c32b868f0cca0c044fe81a31e6e09d449d4563868e01da2afc1fb0a4b01c4350451b8606144e34086d08a07164c3154485a10e420c1f4908088df162c2c8853288c710b45148434888f2d5476944458a7622ca1e8c3d1095a12ec52f43d1982212d452b42c18a4e147c2ca426b89ee4e1a0d4c68105b1024613582c10546344c67b81a907a202446ab838b0eb21d341c6838f1aa618a430a8b63051e2d62135c26b19ee06a41e8838b071e111c0f0844515ad111e65182c10546344c1538d22888b06a416082a31a2633dc1e8838d071e0a3c56a42c18352111404892868353328c67b82c1189609ac0d4838f071636146a280911aae169c222820500f606ec0de87c30c2a1f3c8958d5319de10146a08437277d09ae67b807b038e328a0d4c09119ee01ec3ac874d071a0e24223826704d606a43168b9a888f0e3c1c58d851a8a02446ab82c11896169c222820519ee111c1388ca3037b150c0de81ba888f0b04625838f071636146a28445040a02446ab8ca30376) (ReplayFast.packedGroup 6 0x6442d9821d0436081471182231c36154c2f78e21241205c41f4825b11c63872111c21b043a388c089820d075a06442d9820507ca451470e932b05a24eb462c85ee841b087410d93351b79082638b8ac48323086c10387088227044c9bc8a62822733641ef93a5040a064410482231e3e330403681fb022633b20c8ccd907be4e941028ca11eca0834789806d03f633dc089c033040a42740c8811322f933de1ef8ced840a18ac34d4ceb8412088c78f4ce783b64832557caaf041208846e343df99b2339c8e1842707be33ac1f78f6304123c72675cf5504123c52673ccd919ce3d8c1108dd899cf33641028ce7041208846718dc699cf3364672cf5b07de0fa47aa889d1ead33668bc8cd914c608140f0827299b345e466c82070436081434d862b2386339266cc21b043a388c710821f0436087471283ef1c3633562a983b6874f167c1d387770b29298e1028ce714c601b484e8cd524661a6a531c20514c6339c67193a499ab298c6738205074a45148d8909d2749298e66a820519ce336467591c314c6078c10f90970112424496c83e12111298e019804714c533ae1028cd919ce087c10e8ce31c4933a670f8e1d08723882531d34500da149c53181fa99cf339c66c8f13041637341068f65084e3d547ad808907c23d5a673c21f19b2081c7ec87098e12109c7e883df01120f847e94ce59fae109c7e883ef07bd33661108209043633646e382231e3e3c642138f1507c2022478b4cd9840a3364671d1452361338600d85890a96189492a853294c7006c01481c3022e0a545314cd9840a1fa40368cd90d36336e919909c99b308143f4806d0446086c1d2928b1cb9335610282730b3e3d4a669c0c50051049608586db024933460218e32998f47ac14e80ed148d33160f38c9c9987167c95d914508111dfe3d9877f202d32fe6eb929d1e6132f6389938c997716246264cb780362ffc16d8cb3196b1d243aa862c9967291c0228054994b190423781aa948f291c16d85650b291e46040825b14721a6a28ac21d0a291e3e10e87908a2b1e4428a878e8f2302c4016879119491e3e05880630f1e3292657c83b147132a615a8eea994b00b466246799c8e0ad47444211a43201f433c8f2d04223f0a651d253053d32762dc841489b3079c26c4481871612043ad4c9b896629ea649c2b71d1132463ad872b07160de2646cea5054e3a4a644c7bf07ce0a2208ec11d1f95321e47183b08f7b1ef472648c58c6e2312641d1af0b6610ba491c54b12453056190902c953b1dbc27a850c825f04bc0c040ef894603bc06d449189222a7477984831d912a7623b84791da512462488efe837f06fc97e830503491ba62b48a9d0c4a3054374853298ff06244c9c2ef01f10a0e04f85f3050519864c986608bcb1d7c7f042c789761792043c189069e0b1c0434631825e18c263dc19d0e161c5c2ec856d0a6531de3ba84bf192131d6294864305ba2c549064c73808e077c90547878f0e455a2ccc5290a42166262dc55118b531be49982e1126d318e04c869a98c300d406a4c5d8ad2166262dc5b30e4a08c42f74c5987161dbc373890e8e07196c271870281170bdc0454c578eda49ca628c6771cc9296e52d8e5c989b175c2ef8532989717642f48aa08943078c02d449f893e03bc2504c3d8dca4f4a55fc10b157d30ee77a90f91d9930e63ba844d089205c428884bf07b91a767448e73055e391a281c5e70a061a72417c551105d30d62a686689867152c2f7404f809e4dca618c7610cae0bc4380922f1ac53046608814e821f043c0a7407980f216f40ff4c2d8e8e1d442408626937702a401446838dba26ea24fc49f152a1a0c14f4c2b8a66224c2ca44b7831645cc25b4c29807a4b8a524c6b5227e2b142dd8532943b15a4524490f8ad628722e6c2f10b9a4b4200ac015121d238600a88e08bb700542ed4889802a22222c6c0150b19181600a860488df00542374085802a02120f3c01503cd18de00a863680af005402b49dd802a2772087c015021d257600a895c954300545504c23802a48825e6c01517990dc600a8370984300549c14c1f802a4a220fac01503e9305e00a918c982b00549464c11802a49da605c015238d301600a91b4916300544584c03802a45b20abc01502ad300600a916297ff005488b47ef802a4462014c015005114ce00a85328e0f0d5ca09922f0e0d068e40288010fde1fd40d1485390a6501a33ccbff040e19e25ffcf190416374a279c4f322051e0e128823b0f052fee10e821f1c5913ce10e821f1c85135e279842e88c7135c2314b418ea218ba564c4bb168126e60c78ac8803b0a1400e49b5850a26d223fc763137111d623f84748c4317d43104961867225820f4c45503d103ce29480f297bf00c45ef4aa5813e2a9248cc54d1231091e3b38246907b00c441e473b8a8a1cea222c549088928ce0c78a328ddb12fc3764a4b80da292a004c00918f52fe60048d0497ef00246a54bf58012363a5f8c0091b192fbe0048cd497d3002468d4be5801234aa5eec00919d12f6e0048cae9793002462b4bc78012364a5d5c0091af12ea60048d86974300246cb4b99801235925cac0091b112d6e00a801b23890aee1a282ba96ab13847dd432785ca0c9a5a0c2f71fc9091e17e824687ab06341ea488f85ca223a589d39519b52bce17e940895c3)) (q (ReplayFast.packedGroup 6 0x2674180808e862f081400a8053228a213c18b82b910a626944ce4317802a201c15c82050d360e24429806500a60e844de897e8573081400a80530d3600cc09a88c107120e7c8be426390ce081c10e8dee82b32c4c5838e2b1ef5023e00a805306721dc4429868d01c6098c14788f50fe21fb43d587e50fee03e415c8159062d009e2ef91c3011e009c01449e38bd2176401f49bd958a408a4d1c7790c51267653688b50d2e1602479c1a524fd22164428207043a37b2194c32903f923b6577919a916b23b4103821d1be9225e19b837a9117103c226427d8e8e2d02132c56304c709944d7826316c5099613e826513150c5e10383168d1b378c3464807a7fa09f413289988ee33ba413e826512611c5640391408d1b268c1318b588d0b2b14333851d0d19112e339844a83831c54342404b80a6081444587710e260e3c12b825900960702445c37311162bc2446c65709e50d4e00b8352802b005402d424f849e0b722ffc5ff00360e3c3b98aa10eb507062b681c0893f1f5424f48859c823c52433cdd104163c5a3d9c5af0ca71bac2994015802a194c3d94353801a0d4a3d9c01515ba1eca421d2590d0e14ca223c7ff088e0fc448e47b3802a014c1028721a4660dfa384cf6b07e63dba374cb1506191b161948376844b149c11244f1a44613c421a46858e421d6a069caef01a500fe34486850a65005601f916b007e0054102830700ca22d47de8055006e1c24701460381b2071a0bac88502e900fe00a87b3007e078c46781af033100fe00a87b31bb61ba410281db060a044c01f8e3d041b12e44bd403f80a608148a28af9075a0e3c36286bf0d6600fc30188e304020c8442183b70f920524029820522de0e3c10687c9027a463a421c0d9076e1f223d9c7b303c606c47de45b98b721d6a3d9c20500a600cc09a838f03b64f1c9f246e9802a1ba43d981e3119e06bc9e047b3802a1ba4701820500ca076c12d80a700aa00dc384c6ad07de1eca374c20500ca4e2401986cf89922772356cbfb279d09e63ba850e844b14bc34641c7941a36cc1128e5c81cf1ab435c875a802b00548b5801500a608140ed8307075a019445a805504ae25b401b836506e64be49d685510e1223a200ac1c703c606c49c280e7038e078c0d881af036600540fccfbd13390056102801b03f216cc127888d002a1b3c1028055033200d413c897109261ba213cc279043a23ca13ccf471e9e0f947a440e7838e078c0d781a7040a230c08993c101cd071e66a81db00a608140e3830510ce1c4c38f87290e4a08340218049108609541b583211bee1f22106c3ad00a6081402a8fbd002200d444b88e30f921f5414d820d064209e244bc38f04b61acc0b8850c90cf4514029820522de006c1c7889706fe05c405380551f7a004427b8c10838f076c102806504ae014c4b683210652096c053838f00aa00d40e3871f0e4a1d6c18689270f91071e0ed820500ca096c0538055006a095c7de85b3118617bc2a88de912f5039e25e81c710ce039c95380e3137a1fc43d58100933b06642c0496d903e095a4b2c21d1b7523b678e820b1bb1235e4f18dd504163c6a466c4bb01fd219e4ce827d173509ee394837e84f3081c10e8db4838f014c19c827904f6071a384c70910ce275413e8c1890cf3e2c13e93388e13196c32c89eb04fa30ba359c6b30d8a1d6a374c8a112f50d265538349176112163a687590c510d7e1af908707d642021afc3e307e2423a1aac48511ae42541f2908a83f3181c0fc42518d021b2a0ccc3b9022609ec13e819185c62672089c11304f60662089c93704fa28fa029c05304a206440368113040a427401991fb0e963ef41a9c01913b909460298113040a0944384415182ee05c40a842998a962872128c0471f7a014a110c74f0e8e1b2a0c8c19119d623b210dc21b06aa0d4c55e421b97b20d7c551420d9cb225ea0fcc7550e9600fc03285ad21b623843654053843607e4110819100a64b646e74053832207e41108dd304364e945578113071e006c102820d0bfe014c128420d80360834128c3ad277e0f846e84015871e005210dc19103f208846ec8dd307de0fa46e7889d1ba100562a88015041217ba0fcc1910436044c0fc83ad1eb64efc96c8f5707c23d5210dc19119ca3d8a0fcc191155e4e94089838f0036081412881f900a608362a585b3053107e60c88f6303223d6c1f78047270a3d520c8c1f9043e086c0c8821d1c4a044c10686e925b24222374c3ad277e42441f09096841b00cc0ef91ac83f3086c0c8821f043a389484f909707d2022484841c795ae268a0c8c113032208340e388cd0c4a07e4898817124d107e6312854b0fd617fc2d9801b0ad214cc92a816d24d1071e089820d0bfe06442d9821d0436006c10286e915b244c41d68ddf03f205dc0b881c7249e23342a5862519c2495429985650ace219c5148ce912ca09e457146e9822608340c888cd0bfe0e3c00d820500a7152c2d981df0dd2014c10048cd822608341efc5ff12d90a662f7838f04a215a41ef4223853214ca106c113040a0834111870890bf05c4904470980361c2444b825b0bd2019460b865d11991c260538fbc87bf16545508c0284472234106c1910b66044c102820d0446152c2f783df043608740f08e0d054e36f49388e0887bf1f7c37b877110bd088e089820d075a) (ReplayFast.packedGroup 6 0x1ec2b642d788d622b208ec11d05ae272c85183e921750b5e46d83e713fd0ae617982ed05ea2902132c3ed20e5089e3438574844b402480083e32025085e1f683e71ffd085696e86ca842314748e641c383860f9c1f68f68841f3dd47b5420d93f60bc450041ff842e0caa0fcc01519be083c64c41c7869a0d641ad8aaa82eb00540ba81c7044e085478741c7802a2b520ccd01b07de400a02ec205192a01720bac0152425050600a87e91e4e37f41158ffa819f404c047d00307c2402a032cfed1fe20f847f740578eda177402b405d802a337c9138c4480a70fcc802404b85b2023c3a48755222100561028053002a019402e80cf1ea61bdc2c1814102ea0c0c3ef804a82eb0504067805d040a014c00a80650b061bdc7a9877722be05c43ef82588283033c02e820500a6005403285830dee1ddc7a9838f0a96006c2d992f915421a62089cca91ca5033e00a820500a6019402e80cf0226077c0f081412502095405390e303f105061028053019e0e3c00a806500ba044c15c914503be07842a5801b0b664be49958aa106ca0c841b582d7033203644b28e4a819f00540f0820500ba1a6c1c4805300ca152c06781df0ee2050495582b902de160452382248283017400a82050d360e24029855f00c9044e1c7855e819f4be491b83650d35017602d805d0712019400a86230c4a152c00d8053040a164c2c480cf22f61ca410684f7098208441be40cf802a033c032805300ba0e7c3128510819f45ac02e408f807e0b6202ec01500ca033c02e862306a6465202ec01525b2017202fc1710a1d0176067805f00ca0054029820500ba023c2d981130e261b12089c38f0c4a152c2ff938d23750176067805f002a0174047d1d3159a023a02ec0150b12164c067838f00ca188c312854b0036014c10285b30a66017408981410982143c0b78ae68227081400a801b00ca033c2c4854b0b6614cc02e8625071e188c5629253022501761c786230c4a152c56680ab00ba08444a9411399122472067c015040a09cc2c9861d00be019400d8053019e12f4089817519ae07fc0e382650b12188c31285e3189a494c287923902da0c5c44b426580f210b20e3c141197505d6102805f00ca014c0ba817902e60e2c1328423029e071a132c05f03fe01920e3c5e306f505d61028273002a033c2c9861d097a044c03286230c4a006c02981750282130491c81c68283164c311862509ee0c5c0a041c7862e49620bac205041a09ca0a0d2590981044e02f8065040a338c46b405f80ca49ac0a081c7002a0194312854b00a6044c8dd91b70aca05d402f4113840a00540328623038e0e3c0898053085218942a5801b0d5e48e42c34141840a014c0328015038e0e3c21486252472143c0a085e312b108360328015040f006c65d41c780ca49ac0328205084e014c03e81c710de0c2a0e3c205002a09cc032862500a610a48e1850f028316243118625003605b40a083170bc631341bd9253066d05d6525912e81a7494c069411380ca10a4640406580b600540f0916b002a077c10285df00ca044c00a826512f612fc35d84f30d5e376c2c881750036014c2e992d9228a1d4460b82530d5a48a42418321038e081c32684eb1a5d044e8b582651c7a177c102820d0225174e1c7825b04ae174c0518af880cb1a3400a817500a608141328ddb00ca45ac0ee825b0146177c160820106c6180a346c01503c209946ed820500ca05d42ef801500a6233c9e081af04b645140bd82c119960b52331c42f086a13ac9114265840a014c3fb81758bbe081434d90e322d6214c180868d04ca180c029820510de198c0ba4265840a1a6c029917506c60994403466380a6081443788530d364d14976851f0a5e0d9433188070cae24a23fbc38f05710b9617282f711b90b961728a248fdb00348cc43178b1e16243a7895d062e0dea2efc0150b2608140328a388b07160c38f8c850712177c2c146998e261f7c3ad46538a9607ea2efccbd2305161e2c3848118060dea2b8c54d0e1e27e22afc54b091a0dcc38f871313f1146e3aa874b0d99121637586ef08dd034606881a48653159c586431787161d6c822865284c73134108c7b324b1070e7b683e11eed023e131888507c2084200ac01500b5009e8a9855e802b014c102808f0386005424282b8802b023c2f182050386014c0478015004e0194317874d057300cc09a914527c9009e019813500361dcc3178027153e330a013c75900660ddc1bf8141231e009a10fcaa10d91070e0478015040a070c6ed89a3043b451440641c3802a08146718211116a070c1f78049270a22120ffc205192a07fa103ccbf043e087471f41ff83fe081c1058c3e83ff325c10e8c42838722d413183e90421023e0478015040a1a6c54f83890eee070c28d918903c6011c34c41c3811e081400a869b0eee0e2454f82b900a6078c02381c300aa1aac01a81ff038d0896171868c83ff1c942a881fb91ee17ba0e1c5710d961a040e1408f8572023c1028065002a014c34d9145071245ac18081fb1bb6241c11281fe83f7081400a869b0712451442982b9011e019402983a11bb60c5c0ff81fb24b2147c1b28663111a201a172c2e5142d0c5e2dd8328857300cc00a8053040a1a6c09a91451f7a0e24204918e811f005402982050d36214c15c83170e4a0d9491b877105ee))) (q (q (ReplayFast.packedGroup 6 0x95c3038751046a0eb400d8243088a071402985ed040a0de419b866b060a1f542388055053e00ac29086c50762056479d87c30f961e4c29c85ad1c4e42a41058fdc8cd7076c2f5823104ae17b41bc860700360c3448185da8bd7076c2f58033046611c450645eb80a617b411b81f10bd611c427b939102a917ae8bc83cf06a914e648984c987de210a238c0110991111623884451ee614e47b745ada2521f3c0cd8fdb19de3e6a148d0a319de3e9a029c0530bda317c024805300aa00d4148856b25e6298c02d81db038a081425f8a550b590a46029805b05221afc18284bf0092015401a801125aa14a414f8962852317b4332804900a6015401a805b038a08142608493052216b61e68a728523014c0248055002200d42608497093216b4249805b0bda0a441c4877d0602328c4b142919482072c50482911dd516b602d81db0cd60eb411881f1275a45e4294896e877b0e2c14d4053877a15ac471860919ce298c00d85ad0e9617ac2ed80530c7e506448f405394be295402941f383e62832445c029014a222a1dec0490bda232c53686b90af2329c1de83dc94db24943ba86c8919717b433286c30092015401a805b038a0c3453682051196072c539ce791d0a13141f78f2c94db25c433581f11b8619ba465c8cb19724d046074a638ad64b5252ac05b11c60eb40054a498a1a05bc3284a41981e195c01149478eea47ea011c023128d030e06181548cd7474c3358b490a3a2bb251ec70b0e2e27e251cceb705563a4a506cb5b04a926fe6178bed050a27aa4ddc19309ee45da07bc0f701c1087e3ba821e8187036c06181528fbb2ebc1a28aa28cd7474c5a4866b0fba095248bc17702e2053239fc1a700f50f4e38880db17fe031416e43cf8e7e245c1e740a5814a26ea113c37107a6089a48fca1d09451c7638e8ad08e23003c63346478e22191c48f486fa71a460a2accc010e5d14f6249855888cf1b942334471888a151c29e90c481bf11c406f4475937e2f6419d8bbc88e311c423a8483141911d6238886f217d037e06f8475218211cc8764a2d822a135246bc8d70e1128a60178dd28e3b1c7456f4a1d8e9e1d543ab836a941b11e485948d39d6e234c7294a099e063bc423d8ece9403413423d906293ff3b0c1548e8c93f7006497342e995fe0ba457d49cb80223d82013cfcf004d065e33f8196934729541788076933b0054279497f831e22ba4b4c6630475259e00a93de8f2300543c8496192c218b24b2c9ed05ce29c2494c32d1251258689a937a81c33dfc07089508c6f1b9c1ba4587855a3a2a268c4d114790ca619485330c6e161a034c1f70a650136026806892bb46bc92a919292b309ac1bf49538ede1ca428449298b761bca24ec49d1a0d15be5a4856e923b1c8c28448f591ea40aa0cfc19f1491182e3ad938d0c15241e9c685328adf156c1eb937f0ade0b6a33ed1f901d1165e2a6859687f306341fc467b8cfa19ea47ad06b055e3d2a37ec6b50d52300c5628c348cf719ec37e48f18c2e0a82435c29f0faa21aa224c3710891237687c8a2d1875236e7658eed08ee3bd22f0c5e1213d219e297886691af0fc47c348d3856e3baa45fc8d31c9d0c8e166832303011ef64b087bc89e32c9c1ab8a78828713c42174139828604e40c043498c263a1a18cc319069222fa467c7750ede1992289c7750a2517be2a888f70e1617ba0ccc23b03320902466ce7908ee39fa460ce811d0a0fc473c46798cf239d22dcc5ed047609041b48d848b6b16d42dc4885840a221245ecc9d26f62eca45ace7907de3a12421c3e11db51c7615682b71e7d0ae6040871c841b0ae410682ef05ee2ba20ccc1f106f1014e0cc884300a64002421c3ed07e240520ccc19920251dde3bb8681108522c62ff82a0912f16ec2db80e685e717fc8f542ed85da0bcc03b48898062222234cc5270a3e1a62446c02f1b6522260168dbe910b01e4468486f88ee43aa000c53d0001219e29085ee90cb0dc4227485388461422427cebf05563a62421c303174d12063b98480858f0614163480d8bd231ea341c3470d051c0e1ae870285d71d7c17548078dc225a208cc18502311fde1a68a72862f071c18b47e985ee23323efc64b18e91f6696588888bf700542fd4771802a3d7237fc015199907d600d81f48cd7006c4584649802a19aa145c0150515085e32482168dfb006c62646f788aa47ba368c01517bd0bd60d382f48d9b12f437f42eb85d623c208cc0e50231082e1058864843308643ec41bd845606f2040c01501011b1620e8cc508c51ab615b8eae844700547238e87045636da08bc11704451a1e75084731d4d099e13386868d3314bc641468d89ae0de2343c68715c9044e0898ea48d0f259c1368ada841f083c7c1412d830a04b230ec10917390b6616c906917fd180e11d82030bff08ec19082408bbf41a461145dd85ee2f5a2e9c2f105de29522c3caef09450cd647086cc8447006c11183348b0706243b186fc8b03499c095433396522472111c1f704460cca1e7c3cf117915d63f784a28adb19fc36844f39f563e021f9c5dd0eda302c600925887cf1dcc10a436b90861d6a18bc317226e2cba0afc35102bd08962b18a08807f0e3431285d7189a00fc92982dc842f0c9414e408f844a085c047434b86962c721a9cac525e10cae3a88730862f0d441a78a8285eb) (ReplayFast.packedGroup 6 0x436c07389a48cf719ec36492d920711b2674e8035207a0f84925903a8d3f150c00a87870da11a160ef805a85d30ba44ac467ba07e40f41f483ef2076227481c4583808600342c1813b231d145e0dd81bd0f8a145c9904647a05a1f8a313ce771926391a310d1fb01b118062a686bb0c02473a2eec75b14c249b40ab45878b0e3aba2e9c9a30ba61772300c7190e1a2b1448345d58ece1a7a2dbcabd098115fe0168cdd15b1146657c85b70eb5133e35f9186898f332493085d082d305d40b4801c891700d428c445d943a393a21fc76d0a9a1c2c2ea86230412241a13fc28508ae2232134c10b23b1040e04092c70d3500961428601146500764f68949004a2f0413f8a6f013a062c012810304d2007453d80e5096604043d187a910921e7405c86210d8629dc9ab8a79098229f44cd86bf0d76117483783e90915009613f8a6f003a29ec072802514ea252417784c7099e04043d187a71092201421f93d913720f2453b8763089e217c54144cf803a326a263c2ef04fe29bc00e8a7b12921ce44dc88050f4e12de07284b30201040e13f8a6f020629d41368948820709fc08181950efa45e48af830704d21df41c4801d004a0c04332870f0d0909a600e8a7904d22a0406c84c1268109a64a4801d14f629e4257827f14de03940c5809d04d212dc16f84c714fe040422b9262898f12dc9bc8775004a18ba25bc775004a12dc22b8a7f10321b2c33d8626896f29e413f8a6f003a29ec134809d031612bc07280b90f021e6a134ca6f13a209b4134895f14e90be604e85f504e212da13fc4c714ea0bbc00e8a7b096609fc4a484c714ea039401281010f461e9c4248805146629fc4b8894f245a2a0440d8a7684ff25242638a75031a007453d80e514d609fc17c84b302021e8c3d487a710921e744028aa5073a29dc39c8a912459131e4a48add14fe1204540801d14f615fc5358107019629c2240c19503d34aac02d401d9292120453f8a37150212fc33f8775004a115c4ad86c30a121bb40b8817314ea136c22d875b050a007436a84cf14ee29f422683fb098e215c42d879d10160b241fc8a6f05be259448a805a803b07a400e83c922ce2592240ca371502239401284bf0cfe1dd44ad85090dda05cc577875b0902191c3164481890230b465886c8946f28dc53f857d0eca2b2453c4a378ef229e4012862f0aee28dc53a8767159128de0ca937922bd22360c584bd0ece0bf454d8a36804b00943108a770bfa29fc22b89488c43114c4a4460b813e44f44908796804b020406c8e7c8027004c01280da8b6b16d4305438791122232137c26f070e1882578c23125f10cd63b58c4b0bb20cd2576cfed098a3c922b0d051098a3d32020c561008119862a6866095d34b64331432b8e960caa572c4ef25692b8e3ad82cf15e92b7e2c989a095b300b479d4ad78102321a13fc01504fd21fe4bc8975130a21fc4974aaf97ae2e5c5ea89b7019601da13fc27f14d515663b784f50bd21562550c0cb163526b659d857d16791c7e38f8713154124a62f287c18e7a43322b5c56b0f811d163a28ee48fef434c59543438fee0d0c5574495892a341a098d25312521d6a020c245008204c227dcc3d193a1caa0a9c4fb02a522ce35d89ac8d0f1a1c75447b98a861ee40dd426191660982396c76f0e592b5648783dc95a30f846924a5b94b63c12342c6850eb518de39586370e652b3635d859c936314744d84abd91c6129a558cc8d1ca52abe58e834514e91d1e015823a8bdf1d3c3a385ee8c0315f430040b382ce02ca24fca95093d256600a8fe283f307e467a495392a61b0c4ac47bb81021eec34d4aab835e0eb2539ca7313092a862ec836a952f020434d838f0eb529ce00a904916950ef61de8ca2879b005464742b9879a0ae42484269802a29bc1348a6a8b5b41942d68ff293e34d844f845ad9c2a3d3483085ad20f129b62f3802a822f007c08b8202943b11cc72a491f948a294c22a893a8b0705e42c14007839e001a46ec4a911b90d6e1ad8b228c8f16bc32341978eea065a2dbc5b7123d28260d08cd2807f006c01f4a018c82331a342c7490d0927fe0c391b88ae31c6c2b8412589c20492318c1a11949160e0b68630896f115c25b420f86a230c20e1c1c3041d015e02b862a89e30efc24842ff965e3d145a6421b967e29e459c8b27043613842c1421b843613c207fc2ff01fd25b612d896d02ee46721a1c3590fee0d0c54b435b869a0d0c1ad8bb493a30054537827114fd26a6172911f04e250124b7c08104ae1a6a48fc2531f9d0ab61568f22922b06bc2ad4903940241aa465c27113511ab635688cb1c9a0acc72f46ad9d3e1ab472548e38e922872465c2b1056a3b0a421c9ff1d3d0bde60782f71971185e30b829a8cfb19f481647459dd611e477146f1884600aa362c2851c0d19ae73e8e8507d239ea303c9d308a2270a2f5c9cd08a227a22d6c5470f1d14e63a2891515ed0d7e0d88c1e80574de4015805a80a70d7c4e89084805700ac02985ed18be0472222cab1061900ae015830108e211141b0836d053603644b14445a2f200ae01580530bda0ec447480230cb6072a12ac41d0a69082e09e8bbe8057076c02985eb04620954021919500560c0491e847105361f22015c1db0bd608c412a8043232a05c40bb82350de2076c2f5823104aa010c8ca80a302ee)) (q (ReplayFast.packedGroup 6 0x29b440f4173804e15dc1c7838b028e36143ac874d071218a434d824108664d0c645415394da08ea0a3c09102a630fc64b814710e61e4c4408cac828f01ec02e8027039e1574048853b0ea61d341c687570712051c186415380ba0e341c4830d00f6009c2ae80910da21f143c2805d039e14ec3a9874d0eae0e240a3c68f0b0a18343a38a9680bb009c2bb8718804f009c02e862d028e01841c7838b1b0a054c69a8c49012216fc65085490f1e34da0a9c153048217b42ba415387160e3c3889326828f18b411b806180fa174202ec05d004e02441c5838f19ea337c6c28cff00c248dc66781fd1a1a31142d08541045a0e2c1c485bf193215fc3dc835706950186635814700c20536536824080c333d46358cf316f20a94678405d80c205f40f2802700f60e2c0b98179071e0e2418581e700fa053411b801d18d609141398afd15fe0cfc69d8d3f00ba1a6a030c17d03ca009c048838b0712051c2df81e7046e054c6858cf51932311468686230a9220f412f80610f961e4c926811f0632115c6814153828e01ec1c5817302f20e3c1c4824515fa2bfc0f7833f068200740a98b0a83df0e3c1c48d3b1a7e188c34d417d8b82009c0f283c1028e07fc11e809100f60e2c1c785bf0bf6091457e817d0546312418a8c4682fb0e2c1c7807b048a2bf41c48aff0a8200bc0f7817d19420d0426345fb8b82009c0f281ff012232640f78c44878317040f28027012205cc0bc8239061617ec03e814d003a31ac0bec07b07160e3c1c482450e862bfc57e9129067e1f0c3688ca0804f122c312817d02e60e3c1c4862d0d6e009c2f3884d03960c2c04883c118ca31a412f80b118f11ade316830b00fa0e2c1c7823b1b0a0c2c03e842e8ca3455c655462d871e0e2434d87590e9a11641394625891631aa0f7c549005e3cec3e58815075e1f1c43c87930f8644a412f81ef1565188e069805a8ba3051c1854575871605cc0bc8389029a0f3a0f7c18722aa4e3c0f78ab30ba2138c3b08a350f6a4b0a26fceb11d7a3ae423b84c4842f238c2ba417f860a085c359407182fe01c2134c4df04d112760b7849c8baf1de489a41dd8eaa07721c3c30500b504ee1df8386807300e404d812f8276051c09745b38a9a1bf21e9c54d1401004e00983d28adf1164496449d82f61272278c8dd11b5067e2a6819e89b315bc54a44598c5e034c316444b807a446a200c185030e062449b43358bd227e49c6833487eb1fac46c40278b6608c4200802687e73c2c1d4437b910a10ba1b5cb4903c509ee0c6834f11aa31fa131ceb107de3afa10dc1510852245a0cdceeb0336086c769419b83363bac78183e9113a3b7a10dc3ef1e06066e72f805b25b23b4c775819b277e0f8476f419ba5b23b4c74481df1cce1b443e19129002a0eb410d8f0504c637148e18e71048a066c2108ee084c7086c78281df086e4b647698e891cce1b443e58815038a3bac28a8ee107da0f8463e8efb1dbe310420e84f08437077c21b92d91da63a2473386d10f9620dc40a80311dd618641f6885907c21a7c77d8edf1dc23104278841f1b8a02c422c4207854e19ea0fcc4bf0ca105d631785fd190d05a60aa816881a7034c214817481a7017406c84f702e901760ba803f0846164c20e85e701a600349bc81df0982156c10d838901220fd402e919927be2b4469440d3840e05d420e86230c4a006c0fc844d07ea05dc0bd80d3014907e62f185e702ea00fc21184a90b26162491981f90437188c1038625246605d42f3821b15a609ea10dd253158a1ef20fcc389071e0e34048830b00ba007463c83e103f24eb467d41f9879a2564058898712ea112c4bc41e7802a07e20dfc17702e2053a0bac5930b12152c3118625007e170400d850f247245ec0b6817309820fcc4de82630bce06fc2d8895d0a660dac57786d503ce1064210817506f62c9c5078b3d05fa086a1bdc0d9092106fe91c86250a1e05bc0b881730b2600fc26085e70b12188c22681bf22ba081c1ed8ae6837f188c312850f02e2113400d854b02da162426c816f02e6164c01f84c107e606fc2a585af0f661bcc57387ed13cd098e312850f02e6164c2c4917b2472179c3118625003600fc26083f30a96098c1bd41bf8bae0daa028c55100a215cc1ee849707b64bfc0ce86b711ee14cc31e864124b218240df47ef81b2477c62f44958c7e12523d4c7ef157903c607882d48f3b00e404c80dc8f0f02641e7476d954e1b144a8473f82ca06a417b41478e9a05cc06c81470a1d1c6639f84a08d8311c46bb46af8972211a329cfbd008e12822d6c551087e28f22c1c4711f7a160c87d42cf8a960dcc16785948a331d643a587550c46194a23ece8108fa3a0a22ec45d1cad135e04c84d6865311741538e8f08e63a52038c0710a310b3e36086af0ca507763a482cf0779033e90a8882809b03940c284df23ee09a2025d3ad023900fe02d81e10bce00fc02d8593038a1c64312862319021b0c288842902de012c20e820708462b145738adf0b5a259c067404b8c4a14440b78c8100b6162438c86230a96006c2eb841d0652013201fc05b0e321894311801b007e081c2eb92532832012a01fc62300b6162431281dd0a96506401f458d8c4a152c00d9143271a16342cd47198c4a05cc28845ab8aaa16aa386c5670d97153499646c98e4a26920aec55102ba) (q (ReplayFast.packedGroup 6 0x76411bc41d17e1076627e873b090620420e6ccd517f208dc5368bf717ca07645fa854b0652179c0e281cd18ba2fba0ecc23717ee29b45f28bf903b20ca610284c517b50c6e3c69151272508de1198ba117ee120c5f8823706362ad415b8bda863708c45ee4237846e2ad4176d343001108de0f28339046d0a0e2668be884672e8411984210852109c5ee8bab17ee2fc41d984832256203c13bcc7d17b508ce5fc8015238608cc28084fd08421cd459987eb085247e2126cec507d63b3a0e7c68708ba0ca41538e96809f013c1ec402580b6073c012817d82fa072a0e7ca1f039e09341778b6a849b073c01282ed15b50096871802483d3059c13341cf839e2dac0ca81e90049073e4c78a1f031600941c885dd072a201440487a70f3e208425b8b7f097e073c89e8b77004a12fc46f850726ae2a2c3768b871702116c12641cf931e115c2298b770a0e073a07fc02b048102ce41d8458804b2e144c7802516ee287c0c580b317061d94141827f15b6181c5b540b3970a287c25e898f004a2ddc04f845301660c6c133879b0f4e09dc5ab929901fe2b6a18dc0b3032a2e1400a917916060db406c86a10cca2e1c0a3c657033502ce5c2898f004a2ddc2298a1f16d605f44464025970a17ec0128b830bfa02cc5328b6b069a2c0c0a38c57170d051e2708b6a816700945c1801b01662dac0a3917a81670c6c16f8025170617f41c880b3039f073c5c340b3970a263c0c78b011012477c54584e9131e005404180b3143d13861ab92331515073e5b58b8324664d5c0be8a8b170213840e744e998ae2c0a18dc025170645ac5b585fd0ef213a418d85dd86a20d3c5c391df151513a62fe84e88637263c0c78b8505e22c0440087f5100a224452788af0d4619b439e867116ae3ed417a8b7f034a2e1c37386e5051a477c18d8b60804b00945b585dd170a181e8b5898f06022d5c0658a1e804b263c22b8b8505e20092300c3fb23f117ee25e8a1e85c30bbc1708a2a8bdf0d3c1a6801c8bbb16fc56d45d1802a19e22ded339183116e61a2861c8b1b006c2c645b58102096434d447988f2231c0cd43f787ee078a02fc05f10c916ce725819b0b5b0abc745454f8a9e0eda2d0c1730c0d0c6e8a3831b02122ada23ccef5033611e4776454f8bd213d43b785550e561ccc2a78a4b086217a427a876f0aaa1cac399854f149647fc37391df06ea30f42dc9223113a48b22a7d1ff0bd213d42aa87330ede1cac37391df06ea153c9a685210a3a08ec20d850f01b205c422693ad08e20a84582417f8f7e0fa41444027804e05fa19ac0270669125601384948b07009c2c142cf804e0b3a2c6c0270b59082e013820a8a4b009c2924585804e17720aec02702b916060138600887f009c21f457f804e16322bac0270b6915c6013871e8adf009c571455f804e2b52191c027064504c601381308abb009c30b42b9804e0ae22a4c02710dd14f6013853c86a7009c1a9449d804e12722a0c0270b6514ee01388ec8a2b009c478419f804e067a09cc0270271140e01385ee89bf009c44b41c1804e0702263c0270ae110de013855e81cf009c0734401804e1aca104c0270411013e013804e879b009c48743c1804e30aa1d3c02714c10e3e0138af4871b009c47b438b804e18ea1c4c02726c90d7e0138ac48697009c9c6433f804e2b8219ec027231d0cbe01388928633009c3584315804e300a185c027227d0bd6013875a8303009c0c042e98cb2066a172c2a71d323a3c1f28e9085470a9c74c4273856a066a133c18b0171098e013880c84bf009c98980ad0c7507ce00781f2848b0d9c91f423d86ce0242116c6870ac107ce00f81f283ff0d7c3ec41fda53647843f441fb80220a5416c419d8aa2067432081ab0a661c2c38b82f483df0f3c0488316822f009c2a586b50d52162c47b88e103f5040e0818ebf00f24b6475841039d6e01e475883e9113a3aca03cc1030d0a01e4081cebf07de3ada003d1290f9e001a03cd37900f23acc1f08eb680f3398c73b8e9f039a393436887c30f9e07f40f78ec10776016c2b3855b0206091473681ff074e045c3b880790d3e3ad20ffc58f0b2226a2081c05b1d3e040c2c882e48207159c74f83a71cee016c00a81ef022e040c17441179cee39340f78ec10472090441881ed022e16f475a869f0c323ada08bc01b0a66080c375811683fb398c12183ad19de4efc75941ef9d6e07bc2148dbd03fa3ac473b841d1d6a0fbc75f83e11d664efc02d81c5086e145472641ef83de07f675b938500923acc96c83e91d7d07be0f785e703de1de473b808108b2016a0f7ceb71d6239dc00a826307da0f8475d8eb3124631040e284df1c99079e15882a51c91073e41188090f6e27ca0bec2670a060f32059c7ab0f3e02cc0804179823e0bbc2c08a5682e7114c22b8bf2828f17f43bc913514421164888856f083a1a9422440cf919e143a048c1f1065e05dc067407b83622832030c4af184d017620088fb13e1009e01383b70a3e00dc97d92dd07120e3c312805d0ea60e2c3ac874d0eae1a6c8a28203047608e421280991921017602e87590e9a18ba02ed2d9004f009c2bb805d067a2174635805d80c20174013838f0716051c6c2807b039e00542ae80910a760e341c481730c2a0c34347858510ea21c43e688790da219420b9c14700f6069c1c5875902e6) (ReplayFast.packedGroup 6 0x8b62a583b4839303641b6419f8cca0cba064c2b30335008666893848007000c010905080074194001826480434194001907507d2227482c400380064b6482840039fe6000c83b803f05323e8402d81c51e9a1b443e187cf004210140019077007e419402d81c5002a0efc00d83e120b2159c1dd93bf009212342ed85610192146c268846506da00d444540c98c7e217411640219f42090c1d68cef277e4162001c021000631cc0ef837b18b9000e8328619077e006c0108fa11e9a2d1c001869f0ace0eec9df8fcd20c20ed42068441081e067c0e480c920f110168b5869a880712fc46f43eb8a4e147c1da43e581b2040a1ecc7670ec630ba1e3c3230a290e260e582e9181d0c9617a832507110f0e937871c856f0adc0cd4207856a081a1e0c76f12390ed62cd80650b290ecea0b845316690ebe5268bcf181223245fe4385806609021bdc779007e104a196c09d0172475c92b4201865a08021b6ce7506da005402d81c51d4a3a841f683ef07c23aa47558ea30ace31040eb8e4b114213121b6d2d91d563a941f4889d1d45075e365806503ad032632785ad0d5a0c8460a8715071e0a6c3a480c909450d3606c819a865f196c0cd4329839a084218dd10d00390ab615b82ac86231bc48bd42fb8bce0c420dac2fb14060bf457540f1836a03c216cc0e503160b62188c0650c550bb622680a918710b66229860a85a711ac2ad87d482d30dfc0b442c18f06002a14ec18f18e10a0e032805a829f11f473c406589160192069d145029e4654021803880cb164c0dd859301a601942c48283196a26842eb87790a2205bc9d684a4850701947404149848208ec1b3814912ad085e1bc85ff06fd072601a88c5042e012430240b3810a4d22032c0650b1e034c8a281e103be00cc65b859322d61de40598583146239d2032c0d300ca08ec06985d715d101960ef81e10b2601942ad84c080cb451466d81e103920484356859303c207242cf80d302824f7c0ef8cd7232a010c024879100c9035601a9195041603520e4c13506720784254859301a615dc0dd8283053a117c0e4887e853b04d40698cb503be234414e877900e10a7689892d906f50a0e069877f03c23fc42c9845f27bd07260e4828312fe114c2eb8b248507114c2eb8b368393114c2eb8b0e837720ec0d0c77908b104de4758fbc826b00cc8a28135081206ea090c6bb024226c40eb4121824204dc06985d7277e32d42c4801b0d7615341e0832f0c7e033c0b785b6826f13d4090c5930cc903b635d891905821f5c2c0406d80da4272066c6c5026d0216392854f010a1c9c21a40858a9e477c06683691396457439381a1010a10aa066c54f23be190415089cb06de08bc102801f00221c9c066829d205a4ba438d870f034210ac4b082d901da07342b782d30d12095c14181d10242165c0e4820d15d90a0e0f1854d196503b68ef86410542272c117836f0e4e10ac066801f03420a7416c80ed00321d549bd844106e2474c2a6828300160ec216cc71b0e1e2ecc5e688bc854b006c60241118036305a007c00f02210a0e18889b1251d09de3858717087e1522114ce471d0e08a4081400980120e1211bc009259d02be00480ae84670024434422b80121e2a0b5c00902d50766004886c839b1c6c38782f483770cf47de417594120b620a7c045232904864668e82817f109c40c85e70ee625340408174805f15341af8532801300242c1802e80b3154438b85d9079a14ca017c0090466053c0e683bf085e08ac0e68bc7005e0024090814f17921bec5d480bf107e1e243e68813075e11cc5ca86bb17ea07645cc8059038a06ec5ed422b801208ac119d27117d108ae090802f23022ad41558bda839b00bc09092ef005e0024090931117d20bb455a814f039a2e541f1885d1731073601786bf054a2f92090c14f005e13f427f822b178e08cc0908ab50e4a08dc5ed8ba918fa203c41c83b50c66329a090c23317e2053c5e484fd0242073211bc63f105d08ce5f8814f08ee2ea497280088457053c1df920483b30f940a741cd83b2139a0a7c02f17ee4b84004413f8a06436c1d389a4825f13bc08a8193029d02fe31c80bf08c1018e0228043025d00be0178ba1179204fc03181cd175223f400441cd88f60732031c13f005e2f2403181cd884a2fda031c13f1742018c5e3853f005e2f245ed80310786203c89583c7083e2eaa09fcba100c62f1c5f8813f039a2fdc24d81d990c2204c13b41cd805e2f245f8813f00c62f1c5d0841b0a462eaa09fc063178e2e8437c853f005e2f242418bf70012335c5fa841b1756172430a8bf8805f018c5d08bc7027e2fc4004802f17521be40ec8c2917ed04fe5d08063178e00bc5d48bdb027e2fdc0e6822b1755073629f8501039a0c6a09fc417027e2eaa115c2af050504fe280840510561e540178ba9005a08ac9698233001100be0178bf7027e2eac272841717e104fe2808405104e1e2409f81cd17b500be01789f68467047c22541cd8a7e08ac48d406399aa2fdc004850109fa07341198063080620ac3ca8ba10a8a0c6c23d802f17522fe400a92d3023e14aa119c233179107365d581cd04662e845e4823708322fda11bc32917ea08dc39d88170f9a2f6c99e8bf8865316c427e8329186610740698bf917e215fc00a873b0906203c41c813f1752134c59c43298dea))))) (q (q (q (ReplayFast.packedGroup 6 0x1a321b2c05b08e200348ca80be86ab0564136c2b104da0d52181c303178217e2181c05b060e01fa173c2fb01010b56a0b804c84db035405f42078b0602fa03fc07f076102fe1038912813702fc8a28033013609b41d8808100b62714367869a84db02fc8a2803301360ec403f808108e204d44ee83a50d3502fe1d880bf00fe194a103c4c912263b141f48ece819b033448241b1a1fe2d8c13689ae80ff0b9c103922d00fe020401582d500fe0204561820708e200cc506822f05ce00ac3a8874b248201fc0408207158611c40198a0d03e208bc8bc878706a901fe8a28471040e48b400d805b158606c412b80330cc6081c8a2805b003611c40d8803505ce48b400a802b00fe505c48942e787be081e02d800b034204741738c0f060623a462f811d02b2081c1738c0f060623a42388365248e47aa1b2cac308890c0e32c81ca85cf1df48bc811d00b6002c1808471077a056410392b318c2258c636917a840f0b9c238805b0016005403f869b040e104c180857d026a0e8406a8435077a31b49b342e788e2016c005802b09161a6c209830107421b241de896285ab198c3a342c38a5e0a5c10142bb8d7e14d206ac47101a909ee30a8275802a01fa134cf9904d246540cd4269a62609a4139907e84d3012486e937921e60fa487342478a862252100c5670459028e2b2822c810f2aac518404d810e2d0c50880e500fe028c00e804d23fe09ec59540a39422021c5a1807f128e2d2c464922b165501365a6801d01462d140268b3a814728440438b4300fe4d5c4c1807b16690136508808716861b6c02640879422021c8ef80a3097e2cec5a68b4b030b195423940a3810e09d4595808723be2d3459d8351010e477c5a68763031a01fc1cd88051006224443e80a3030a08045a5877515ca2d1432d89e484030bf42f284bb0f810616051808723be2d343b1807f031a0e6c401887d100a224425484bf16960bf449440a3810e477c5a6807f09ba2d149ab84031696260c1d9888c810f021c05187f70401028e0438b4d22d6028c1818b4b0cae046e332834c814745ac58b811b01462d2a08dc087169a00741618b3a81470c1c2df8ace810f007403f8b3b01462c5c17181c923fe2cac1868087097e10445a240a3814617bc8ff8b2a814747fc1f2868b16761dbc00e818500fe2cac1ba82ef072a1b9c043880905ea2d1441985f102361b5c1fd898326ae2cd404f8453087901fe02d8269057601fc18082471686128c3b780a30d35091e02d826900fe0c045958a11031a0aec5a58671096a091a03fd16b00fe1a6a123c2470b9a127203fc2bb169609a402d8915168612c402d8269035e020412d817b05aa45ac5958983031e4a0c3a7866d250201fc15d8b4b05e217345a691df0bde364414e864f21790aee02d8269060a1a04871808125061a6a134c4a323be09a48bc8b2b0bde0f92134c4a323be007458b805b04d22cac871836514222d2c58f82bb130509a619c84a323be00743b782e705be02041c8818906ea1b9c17a840109b613b459d8b4513e61ebc3d8885510060e645808737169609a433f8b4288030e44173830d0102100429a44a3969a022c50842e79422128c8b58b2b162e0b9c0e444a39422477c0458b4c893b00748ef8b4c806323d401893e288f716cc0cd82b508f503260648842800f16a437f800710ed08ce448823289371af433044958132034a05fc0bf0c5512364698027051111e628f911c836300a40d887d8878f0f1c14f40df81be4c2423c4483a3fe18da209d1790d350ab61568fe887b3251c06c42d9868a104a0ddc35d157d01ee25982d8801b003403d40c98192161a06ec52d01b904ee09d81ba83f71da41ec401f803e07ea23ec643093909ee177827a809b12bc02642278bd215c2105c01b0ab1010600a804081bb1474113403982f6125200bccd50fde465400c80171bee082c53691df246645e42e580dd10ce0a841ad8a58802f46540218045002e29b401c447b8552392223bc45704c911ce33282098916066a0d9c2ef05e229a203cc2b100f1037622585d90bd2477c34d805b010200d400d80dd12da06cc29982090ab111960c7818b147d118647989d888bf237c06c42518eea0942127c17b049d1176458852f0c05116625f8714889b12fc95e444b85fe022c214443f930e28545a68aa1169d0c6e3be81952686143a103c01514e500c610388f4805b0c6c018802d1c510c6e5148f6a861f162c2a041fd8c6e0dfa0ddc8891c9d056e34085de811710fc02d80150dea112c045916b22f20b7c180815b1632261493287a50fca103c19c8665069a0d8c9ae8b2082b7022c8bc833922d6016c18082df0efa112c21f80150ebe195c0ad818b061e2c4456487e90afa272458b85c1195d056e00a89750ac6223c18d8976811710fc00a844b089a06ec045843f089a195c3af801509e6056c595408b811607f44d6444d887e06ec461444b887e0054870443f8eea47ec00a801d06ba016c37a90e304030dfc1f241bb8376016a051c05b01020c343dd81af0cde1a2c051825705ea16ec1004429802a4f5c508441f84220cba17fc01505fd105e32b84f8882704245d2440f9ebe3d9a204d2d907ef0fdc02d44058a86145a1bdc6c1020504860908acc865f15341da42b3a03a178214cc5550d4d075e35d81d70a9e0842132c48b1cf9) (ReplayFast.packedGroup 6 0x3248ef8039019a19b423e811905be1cfa064d2e50396008c32d80c9033500e634d81d108ce1dbc17a800b0072136c2f6934d019311c49994039a3be0174972845b0952072c65c84bf13b611ac07280c901fa0b7c0b281a902de00e423d40c9a3be03340e8869b0f461e9442487b1108231442dc8487011a0574327830506d203220b0d2e5092612fc1c488b3053203fa0aec1b116be232c0d88bb082ab0a9c74d413384e60db2062c0c51412149450640b381662f8c9a4412d8a5e18f4320833082571424285874916f904965e683148247391c2628e78824317546278c5481db1af42a689b10769017e090808f00ca006c07681d7086a10ac03786bb07d6017c20a8123098e2b0202fc12100ca006c07686bb0fae1c342a6805f0ede1982091c6bb02420194330411b83a2099207bc699047503761b4925c8137016c07b804d01ba2ae41ac89d30106061c529811b0392026c1718bd51746041c012809d0c921e6c3cc87a70f6204ac09184db02c24d4425480fa8237037407b804d15720d6452983e502361dd44e98083002a005c183830517aa05e426d81fd25ea142208dc11b183603dc026812523fe2f52092c015025903de07b8bd5024a122460d4125824a046e37a811a824b03dc8718bd481ef026c07b411b81ba16f408d40f78266306407b8124826703740998c1b0392294c06e8ab9060a03645d1834f00d6040c1b48bb88267037455c9413100a1e9c5298133060a2e8c0718c7e826703740e441258ece03744778ab881bb294c9158bd513a6477c60d818f01ba0d4494d82ef100a202440087a70f3e1fd425b82c9181a00942018c1912220c9c446815f15e62e8c4c085c102c219bc146824525722ee206ec12513a6251c0998abb01b904ce8ef8c1b13a605cc9ab8c130db604945ea8a53128e306417e826b098224448fd874b00b6064c0c780ab245a04cc64f929703022ee4082834116022bcc40080e30fea2e8c18e81e504b904962408c1913a61a3c09280b101b904968ff8c1918361d7c4e98a53031616f48bd922b14ca13ac55c8125182504b660c812d14a5037660c89d302e64d5c5298c1301ba2f54096c2fd025903768ff922b01ba306a096c9d3031e306462a80f7900a1e9c7098a5281bb04b455c409b85de294a035c10905de06241a780e3051e068c1cc87370e721fe416c404f80ca288200bc0172466005c2f380170bc6013c02d801700ca288456b81a0809f005c02d80650aa6109c0d083df0102108c8bd92df043a05a2015cc5b00d5005e00b805b0aa2013c01585ed0622108c62f85350a1614249a4830d02de1d2458a404f809e17648ff801700b6154400d83c124121afc0b784cf0982238c374404f82ba005e66a80170efa188402d8017005647fc36182cf060e48ac08b801500a5012e19c82210e5d005e02591df0056016c0f080d9002e006c1868471189631dc02782b912f6014e45a8e7c809f1dbc233853b08d22a5c9ab8c86809700ac1b98017061a012c07b88df18ee297c1bf8317009e0f5c029404f84aa0bb2025c017061a00ac1b984bf059e4b5403f40178056071c07a804b002e013c06e8373059e086c1f2848b09ee05549d6809a81bb013c015876f23be13d439780d90442040a027c017038e1a2c02d83050056006c21b804f0ede1c4c1138a97190d013e02d83050056005c0e380f506ee0dfc0c984f7252e013c24581be809f0dfc0c98377252e0dcc40e84370135005e02581c701ea016c182802b003606dc06e80ff002e09e41bb837f032613dc8bf9297026a013a00bc1c70096006c015805b060a06dc06e80f50416086c00b810284370c5c1ad81930b964a5c24a821a84f303d434591df0bd21764389822706ea14cc30482970fbe19320dbc54b059e08043eb876f09ea017a06ec529036e0372025c1c701ea1a2c02d830500562a548a0820100964d5c0748b148097141c1b9804a838f016c182802b0982254c02d83051342130401593790a0e09ac08b81c711cd09b61eb80fe84430d0c3738316833f1bd40cf42078dc61b842378220840712fc29a402f805e1ad419741ef8fae08042244117881e0d3207bc03f186614642d7831907d5023e03281170cc21ad4354838d003611bc31e86bb040615340478af10c6245ac46f851106f205b419b408f80ca045c33086b50d520e3400d846f0c7e162c35d89c70c62237c22f88530dda019408181ef01ee4b54047411780ca16342f6801b022d080e03286bd0b1a126a0bbc8ad0ba501ce11d896e809f10b4039817102ee110c027849308c507de2ad81f705b613040b7827883ef1a04260414385de196c94d88050fce0afc401887d10121edc3b184e30e0e04ac38186d9037903fe07f807f040e080c015814282b3016c0ed8202828710d461b80be81ff07dc03fc0ff245a05642fe805b060601fc0ed83b1129a26742fc407f81fe48b40ac85fd129a01fc25040ff8762050c07f41f785f6016a0a1c05b05ce0682066c0cd0ed903fe0a180ff02b30c0c34d83b081ff081c07f8747040503fe8a28143040e04740ac81f7040601fc35f802b01fe180c21a93431609080e1aa85f882b345140a182070d32080a0a1c05b02b2050c0ed826d0bf1050e02d811d0762078c00a807f0d7e11c40a1808105aa4e442464143a28a081c1b28699060607c401580ff0286)) (q (ReplayFast.packedGroup 6 0x152c0ac8325052e06da061c0d9007e005c04d81c904e6066c154815908d622fa02cc03f002e01649d481c880b3115c00b8058811f030c01f8011002e03a404783a90636037a047c0e9007e030c04792930022335402b84a9002e04a405e812b0cae17aa095d05507c20fbc82f93bf20f904a601f85c108ae114c2328c0702be2f2a074c08f00221992047c0c3007e004466a8057097e0f6406f805f011d037e2d0819b0cb6034606889e908a6301a068c45708a2273202cc0bd039100468ef80d9241205c4008801707e617b401f847b0d5a03442da86788023005c8ef80570e4a1c2c06c85ed02d2190402c801081a31ca4190854f07e900c600b80308187122c0598cd500b6005c1b580fe811f15e41364011802204fa02bc08f00ae0582047c3c10cca00fc061808f0af21f4a061c0170ff6028e3ba835f194d015e02b8471053e19142948a5d002e4afc11684a100ae11c414f80170c8a297495f87d5002e45ac5188003007e011c9c291950d0e19e404d81a9050a2aba02bc01700ae144c051876f153a17640e680e902de067416d40a3802e015c28981ab04d61b0c00b80570a26028c07486c3002e015c28980c309b2034438a914102520a5c23640c3802e11ac06f80c281d31b0c00b80570a26142471780a389d6108c06c80e9115a45040614057802e152c05186810eea4afc1c6864100ae19a2051c22d07d6005c2b480a305b605bc10e803f0fae05ec28a859d0402127c04789bb0d8604ac21182d3134203640bb80028187174c061421d807e2a74619413f807e044e2a8813e806300c49388112832331bc1778190843718d40e3c21b1d09066606c819e82b7005c0cc40f78aba094c1c740b380b6077c10e80ed1562153407b80b30eee11c452e40f7809e087413280ed1562016c04781df0c82056c35481c70d6a03dc1e986ef152d056e0768ab10c824bc207bc1df25b2071c238914501ee0a7c019815a843b4de408941578aaa055c10a421b86920992105c7dd0205081e1558e8e828f19cc95386110fe60762034c023028e303a00dc01b00d1049600d812483df006c0f7402f803600ba0fec01b040d07de00d830e80b3006c02c41e780361ea20ebc01b0b09074e00d8484814b006c05241d18036087a0e6c01b13c5043e00d810e838f006c23741b780360dc20abc01b02ad06c600d8bfe8053006c014406187a229a40308c1c8353275425e893a82ab3ab40aa8e5c8347370412683e307e23b6a0d0c3fb24b5060e1dd927f03c505e625791a082eb409481386f92041033e170807705c62e5a03ccf3307de3ca2015c17500f20acc0158241019d01e61bd90871ec6005c823807906f601fa0bac03306f6492c07f40cf84c2013203fc85d01fd01961fd832c809f0a0c015c03f0c55004600b8723009e019497d802b0022190413181f7053d01962ec80ff00af006c3858717011e0d2c4708276809f1c2c00d803f0e2e005c19a92dd01fd00fe2f3803f0506335403f403f80b6019401f801706d500fe027805a8057005c02b847b007e05d40818725084620bc332863d22f6033c4a3816d0055015e970801701aa3ce201fc553002e015c01f92df00be11ea0b4c1750205015e00b816900ae4b8479c405782d230a4412827d0036154c90d92e10c9a308402b92350e4105a600b817502d2040a0bac1e706d905a600b847b104a1c941f3866482b305640b0c017091611ea0acc1591e82023c02d415982b2335479e415987de3cfa0a4c29f10d627ea06ec547048d036e46b8f8281930de41e7810281872684001402d81aa00b401e92e1078501a61618069054102fe01a8a08805b00b402491951d8d00b602d80bf05f6030c826802d01fe31cc7b582b5054e3b1c8589037006a153465991008187078407f402d80b600b47b580bf01864134329803308e2077c506822f0562420a061d37901fd00b691680bf005a005c4b4402d9ed6099482681d3005a090c850801501fe016c0618f3b0f861f3c67781df1f49030e2a18547018502fe7639335017d031600b916a818742c404790ae817f099402d8081017e030c12d817102f6029c0f08f6b209a3b1c01a80c5054e40da061c26500b602fc032869b22f20c6c76340bf80b602fc85780c1802e078a05fc5c104ca42b4315827a815f480c4f2403981b2251c01c408d806a036c06092e5097e229a01cc0d90e2200d401c818304be13dc061403981b2477c0118c0f0ebe1a6c388803524de0bac382808d13b6069400b8495029211e4485400b83a21a6c05f80230072303c00582f707120db400b830d015e03740ae40afa3be017406683450206073434589db01ca1c140578f108073058401c8159019212420b0c69b017e008c2f681d10a9e037451784f102ba05bc25c902d1d2e0a3c04683050351056605f80230233017c35f854f097e128493f8158819302fc2a78022817f196c0cd92dd0dea067c32d819b017e1dd43bd81d10d3604641b680c902ca1a0495b8fbd228a180a08ccc5f0a11032632d819b033e0db40b281a9034a11840b7817b145e0cfc02f82e51cb102fe0e88017011e329c1b6864102ca118405f40c3a3be008c0618947033d030e63191df0046196c34d80350326030c1b3815d0e2249bc98991fb019e1d2433d828f011a05d400b8431081a242a01cc16108d6276c22d81cb1972) (ReplayFast.packedGroup 6 0x51c8ef81a9004600245cf84a913822f3c4dd80b70706290c5f3810d008203945f084030cde25f40e54041813e062c3c0822a8013477c4e080e7028e2f3c22a809f0be606a44dd80b70706026427b8a43031605ec0e280e301f2069c07e8be70dbe0434265816b00120ff41ff87fd106a101c020828f063d03f625491df1486038c4e080e708aa027c2f9818b025e00d417192e301fa28b40d087a2834f237c065817281f3290c07189c1035226ec05b818b05c60a3c16287f10f5603e20a3d1df035226ec05b838309ee290c073802302f62aac1d691fb26ae2e7c0d39387128e1d745f384a902e61b7c0a388a28397072c938819a8397477c0b9865917b107262208d9526ed013e0278a4080d3013c0344039809e00e20aec04f02b9026e027809a80e7013c03941bd809e09ea026c04f009906de02784288357013c21f41a9809e0bfa0cec04f03f50626027896e819b013c066417b809e14e20b2c04f02c905de02787d680ff013c03f4175809e15aa011c04f004505ce02789be82c3013c263415f809e291a0acc04f1965035e02780d6829f013c1dc4149809e1a6a09fc04f050104ae0278cb88253013c45d4125809e25aa08dc04f128104660278b708227013c5114111809e2e22087c04f171d04260278994820b013c5b14101809e2a3207dc04f16b103a60278a6681cf013c5f540e1809e309206fc04f175903460278b908193013c61740c1809e2e2a010c425083609941fb801700fa227401080c901820fa40ba40c98a9e031602780d08187184c03e40c1a0221be4806401d82820904060801d06ba030c06c86268187013c8bc82ff04421cb2060c24123be45e42e5835a80a7014c05dd3790cf101de0609027017601dc80340c18cf207840278679281e19e434e80bb203e401c06083e320210306027859d0b320e1c0a440bba5b2099481383e9113a39ea05bc04f176a26cc1428bc28163013c9d44005850a275a000c5430c32170400a842b00024b6486f915710ee21ec89587cd1e76001421c889d21a90006027889d25ba075430c827519aa00541f48d6b21ae02dc20d82411c620ce499e8405016200040de87c70d261a5c34885a50b461f8443c81d90516173c405818910c502de44e83e900c63b62054cf8525b23e441f4889d1ef10276027844a81070ab452c82ab0cf501f62458e8680ef0fbc132402f8ace0fac017406b8c8e4502031c037186e465406c806313cd019625c80fa80b30c1456540578afa1d9425e8057110e22642d340578f421eb41338167020100fe3a088fe803300640058017158d006602d800b0ed607f485e400b823213d432e865f0ed6015c02c87550ea206dc08882a500161fec00c85750855002e27a80590cba197c1528111007e477c06c8a9f25ba053c0058cb880b3197c1db91df00ca016406c803f09ea039c238880709e101960fb805a80b3197c1db856d231213d401f91df00b20364238933311ba370202cc76b079a4eb449280a8807f030401f83a70a0d00fe240865d0cbe1dac0db8111054a009404d81cb007e136c03289b7178a01dc04e845500d61e5c4168059079201ec5e884bf149101ae2408267136d019624091df007e136c02e865f0cba06dc04780c10ed61cc4042833902220a940e5809b004a1d543b4839b10021f6c0328955138624ec125882905de069c0f281c90d7e14340b6816f15520b744d5806b133d019624091df007e136c02e865f0cba06dc04780c10ed61cc419c82a5022212040e5802501361da41cd88090f3e05cc164403f817600fc240865d0cbe044415281cb013600940db8083136e2f140c3809d08aa019405b89ff0f2e0424085882d175e2f4c37b84ed0c01019632e865f054a026c2408083136e06dc5e284550176061c08881cb004a023c03e84f50a9e01942194083817600fc240865d0cbe044415281cb013600940db91df031247d440488010f6e1f6c04189c31052079406c8103024e46fc0428105155226aa041c0bb007e197432f82a50136120408881cb23ea20243db8769036e030c041914907aa247a041c0831662491c5db85b91489030e8fa8189263d02ee01f84810cba197c152809b036e477c4aa8aa3136a2ab201fc48123be00fc55180bb248e17ba01fc48123be0d3c1ac87dd248e00fa060c6e70e1e12048ef80d9018202ec08140c181b2082a05dc33b069e2a62055c0571df102a632f812480334b6410a400d80320032051c0171161024e00a8228810f005c122407f8f76016a02cc0250bee2f12028c16d09a900fe2408b26803f0314018866500a200c400f808f007e0164132808705ed0166018801f007e005c83580591482099202cc059003e023c02b8017015618241d6927d0e6a48b412c8419152608c44818475208501462df8031003e005c1068665139e41aa018c031003e023c02b803f00be028c30480c5023601fc0288cd501fd01fe02b805f0181016602b803f022600c6018801f802e45ac02c8057003e017c66a80ff097e15e496a40598cca007e0478057007e007c4a3819300fe152c16780bb03de016411a8367015210742458093021d01fe01f80c319aa005c03f836c81874ea422b80bc80b300fc2a580bb03de1084814401f99aa023c02b801700b21dd425f80d90186115c07081c904e606440cd80c902061a0412882a9003e))) (q (q (ReplayFast.packedGroup 6 0x2a3a004c76100e200242e38087011325cc02d80cb02962bea043c05b13ea45ac180856313122a140c5807b8d060092004c76100e20d1c36e916b05be195c3808009114901c60438a8700f627d4038407b80f62d940828a19131609fc5af40879432262c082808716be01ec13f8b64810f01ec5b2801116ce04143b2805b143245ac180865716a20b1c012407b802212043ba8b6700f647ec543407b82ba2d7c082898b1046201440487a70f3e115c50c805780ae0092038c00515f901be0028a0480db1afc104406b89161ab2033c48b06d9018e06e8f3a80c303441a88118807f26641a8898c803f004400f403982fa00e40954031807e0482013c14900f9000e0088061004e000c8bd837906fe0c8404b86d31e860c3414a8a0d00d200c40294003804e018404c8095028a45ec002804d0006064c19c80111e860c3481a837703120c8c14a8077014a195c59b8985136a2cb2013c535070e120418486c70002009c25f8a6301fd018615d805d8022199202cc3bf0345015e0c581e900c901464808a0a807b1ffc06c813d007a0e2a025c665022d01160088a15008209c40db805b22f22714502810706c6284c1128a06808301044958045127e042c08d804b126e01743b4893b002229444a2404b808224ec008894509020662022c04b008a046c9ab845112710116008894500b601140ca84810efa250c1d5915f06c20c0449a856312650116020892b002225141ae811b008a24c42fa84c3116e22e449b805d0256208c30f826f101220042e285c310661f6c3fa84eb26ae24e4050882924ae0fec03391f9250a24d41499294808b01140088944808b13ac0228041125624ec37a80d90cca19d2022d35709d61dd402d8045097e1434079816f02e207d416881f8808b120449b877502364d5c49c85f309d60114020892b127a25c402b857700b224cc02888090322504a028c0eb0cee0f2c4288833243a123c21d84a908b60fec028850c80af0104495828726ae24e41e584eb21aa24ec1e584ab219e017c32d90d6808b046c22891fd12710106915893b00c600444a2893706a2018402b80410cb6011449f84dd072e0b7c05e84590321018e0088945126e0d44095813f00c624fc49d80570082137432d893513ca227c3fa8bbb228e24cc14688f90cdd018e49d804589de00444a28041089a0112030c011128a1b7402b8934808b250c0208057126a1b742b18933008a003e9ab93810132003a022c937023624bc0db85c7041d003e08a819301ea0604277812f001e4c4c96d866f0159010602b89350dba011449b838102361d8449e8947128619543388061127e4d5c49c80bd0be608cc020406189ba02bc44d40579376012e002892e808b0d4449b40418ce212b4866402d8dba08dc30787008027004c03881888027096c0a440118a9e13d4008842b005a48240b8816d0a0e1dbc009820313c2010402f870f01fe124c24b83c503920bd2020c435085601bc8d9934d187a13ec227853d026d004e8ef80d90a9e13d400885070ede004c020872b08ce1242009c54f09ea004421a802d002608bc8ef920902e2141c8ff8041269a09640be820501b2016c0e28122802713d4008850723be004c020c00b098100b600c850709ea47fc3b791df01b2040c016832b0e6649741a9821b025100b600c85e90bda012c1a18221005a04b43334035800a00d4026403b800a013201ac61b018500b62a8808f0c12075a010c0ff00be070a00ac08901fd000601d911d25b2000421383bf0aaa00b410d83bf000200b420d842501361d1433e8288800300ec8e885ab0042106c212854f22f6018c2df8015000200d437c819a806b031439a8022802b109c20d80631e020fa444e8edc8003106c212800101510016002801f002a08140698093002a081409a4031a5b2008200ac005003e050406a822280271dbc2414005a3be0364002801506da004c72382a7056239cc042810280271744002c017000a088c1028005002a005c03e91df1c8e084c0368e68800b477c06c4003a3be000c4a3800513d611dc0644005800a251c915800323be004c07389c105f2032c22b8b75173e015c16f81b5122a2aac1d7807b17c1004e8ef8947033a000c002818d05fa07ac1ce40098f4e384a002c00323be03a423b89448007477c00a800322d627d402d8307060206aa001c003000a477c01184bf12e21dd4004804502f606a40c980310026122c02082ef06da1b1c35f8305013208ec07b87c9006e00d2022c0e9050a251201ac7750326015405380450272143a009d1df004606a41b381f1012201043ce823e800b477c0048005000612a401181a902e6004c01a897d036649bc32c823d0cf602dc147833b00c219c4035828501be19bc070406b934e19bc4ef4061853a31c40c689448027477c33291df02e600241748005800a026a001c00923be004c00188df03660c341b64041804606a4081839306760db404380b68007004c00491df004605ec0d4803509ee4af495a81b3061a1d243a5800303fe031c07780608027477c011817b035206bc27b81f3256a1d243a581b904ae096c12780bf02a208bc0df4009a3be008c0bd81a901ce290c4e089bb028e2f3c0048b9f035e004c46f81730a6201ac5f04013a3be06a4011817b00122e7c0d7809909ee0104097803525c644543a780128083) (ReplayFast.packedGroup 6 0x8ea006c00d003e194c120400d803e128406a8047001a086c0a74047803e194c11d84a1008e45141fb803b0eea065c2af80fe807f0fb401f402180d20992001c003004100260ad8008809f090c0274069800601e2032c00301b5006e121801a80c7090c22e40618486059202ecaab00110166121817480af283400440418006070a01fc0030e1100ee121884480730eb4004403580062422018d281001100b60018f288057000c7c6402580063cba00ec0031ed900560018f248027000c795400f83e20022006c1af0011001e02f806a8007000c2c180128007000c0068007002a4b74007401580060034003816901da213c1f78a388027122c009800d000605a400b80ed0482213c01a8a38802700340018f390106005c9bc8241003a00ac0de8269055e40ca006d27100264b740064013801a009400980ed0029009600f800d000609040098025005a00448bc809c805b03b446040258d7e0172011c0110139004e001802306d90036938800780060adc081400381aa003496e8013001a335496c80dd00061ffc34e8a5b037a185402d81db03360abc73080251b7208bc0038a3a804b00142df8ad9080a1f1c32b88aa8007004c0068025084a000a012c00d004a00c40098cd508e24e14021802d0a420eda018ccd525b216fc03e80771d0a3a0434a8db704361012012c00d19aa004c0008471270a010c012802d0a4200dc8a2889d0c9614bc0f38ac3004e1302016c3c7053e22c41cf807e804f0e1c54f829b064201ca012c00d113a4b643354013881200360068013153e01740134019a28a007c1b78211121a27f41d693ad0605004e006937900260054013801f230210d2009c00d26f2009c06a86bf00263ef402481a280274de400f85370d7e00142df813b1e762304005868f1586004c2628579003241ec77b8059097201241ed83ad0255006605583f11e01004e768907b1d9d0036013802501aa016c00f8155005a003404081bd00321a1401c86a90d6a0c2c0058013232e074c1be400da2d60354012802d00b600c47de822f001a03c40b2836c80630354012802d003e055401380310072006430a80b106d900e60b0841e8063016c00580390062017c2c8866906da18fc0e780ce806316fc3478005003e05542a1813b1e7600c401640398d1e001400f81550a8616fc09d8f3b005a27640ef8031a0f60062016ce75054e39ca013c02501aa11ec9bc8962804b11c402d8025010a297401383050cc9009e238802514ba02148a2805b004e00cc32981b1083e1a142c8815e804f11c40128a5d0fa247ac189808501aa007c09d82f322d6016c940837f0292009c08f8e69043236da012c0d508e2016c099802d0062009409a8fbd045e0034029801100d100c61d08301077a0a6c1b0808100a500962df801f01aa04cc9bc80050276018c3e187cf005a11c40ee8ac3228a0c3401282cd06423054150852905860eb412193ad094e130416b89a1098a0a42016c01f01aa04cc9bc8557158611c402d8387060e212c14f829b0a5e0c840128fbd067a07442828002804b01cc02940238562040a00cc2a31d55003e10381028013003c004857b00de003c004857b0902001402680891611003e012800f023200645b9857d00222dd43b08ac914350066011800f003202345b64019801e26340168a1b03161dd408c8457002200645ba402d801e00b2011c00f004600b625c8a1a8047003c0088b750cb6067c08c8761131a008c46f8a89030e138c1ae8b551dea13ac5b740238022003c5ba865b033615e43bd819f0eea016c25f806d0d56017c50d836d05c62d4c95b83dd02ae03fa00cc0e500ca1e8c42a801916d24d5c8fd8b6f23b62a2200cc09f1241003e00c800f0ed20e440188039050a1dc487e8011009e008c01f929b1002200c43e803b019a26ec03886dd005a464438087410c321b3201dc0390722006401880110046003c87e80b5004900e600c8031001e010401c894b04fe2a3a01cc01100620064007800500ae00ec5848b931376115c01c807080af004400c803105de003c1fc8805112226644cb84bd082d01061a7801900620bbc00783f910121edc008803b132e2e4c0dd8b8d26ae26d45bd403b80620bbc00781eb07f100c600c800f072201040958a250022289c0c78457006100e60078285031e11fc40288090f4e1e7c1338167132500664a3800f00720a140c78011115247cc40288090f4e1e7c00c845700ae27ba00cc025001e00e4142818f002222a48f988090f3e1edc00c84e3024e058c22b80b880730064020818d05de4a6c40287a70072252c201802502f2264201cc2ef0d5e009200cc0110032003c1c889990046063c8f98457100a202451387a70f3e015a00cc3390032251c454400f801e0044068400f8212063c1c8803b00b6044c03d810100720ce41b380710dba0bbc94d88050f4e1f9c012865b02f20af49ae824902220a3407d84dd034a0304182800e80731bd40128039030a043a01cc02500f6040401c865b00da237a01cc1130dea0e4403082ef06da00e47f5407b86ae044c2df8143004900c62be865705e200c2004c0710012004402d8a27090228948b583010ac6285a004c009090200445c9899901a2016c8b5830101962d72004c07100121204087875f010e00ea004c07109021d8400489970316001458489f500f6)) (q (ReplayFast.packedGroup 4 0x11ec003817708e20a82005c47b003e11c44584001801a000400692dd003e0904006800f270a2274021801b08e200dc00580a2801b003c00f800d000e03fc02481db1f7a015452a8241047610bc21a801912c613ac165400f8ca60fdc00f81e3001a001c160823b048203fc007842f086a060c2b98b4918a6102c8c08499092e11ec09c81c100ea085c09883a3030100660ed801f0482001c238801905e60c343f1892706524b52007c065007e00ac1f7801c801b003496e8020801b014c44e8034800f001c02d400980be02ea003c3d9000e0784004800d000e0c142388037113a37c4199829f0017148488e4009801a04740068007060e005c0ed8471228a012449280291f7a0e140a9800f0d72137c00580270072135c004402780760bd402c842e801f005c223802700a500360068001000e1b1c2458305060e4bd400b8471228a22749c282410476010c018800f0536006a018c001002e0904363848b00c6006e0bf803c801b001c182830725ea1b1c0ed80ff08e2122c02986c7002e01247de8963004e0532003c06721c6006c00f8239001a4b64003824108e207b4020401b803600340188191029e115c06a80b28063007c96c803100ba08bc331401b801a006c030819108ee053a00dc6850b22162c2389145003e05644ec80330036) (q (ReplayFast.packedGroup 3 0x2004c013000a0044004400780061b0c00a8011000a004c2458c5f000e01da00ad16b0005004e2408002801b001400640038006016a000c0010095003e0008044801b0004026400b8002022a004c0010355001e000840e80070004011800303c200040018017000d000e00a800b0012001400192d9004a00b41f180130776077c2ad400989160022005c001003e001e2458005038e0132001c001035a0142000c05b0006007c12085830001000e06a8001800e000496c800b024a00bc001400b800207848b58001000e035c3568177001608bc01980190cf200341b4800e803311c402b400f800e013c0cd400d8002) (ReplayFast.packedGroup 0 0x16c006801100260054001800506020024003800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30630 : (runProg 6 (evenMask 217) (s30630,get4 s30630 0) p30630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 45] [30] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h36 h68 h72 h76 h82 h88 h90 h100 h102 h104 h106 h112
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30630 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R (R Z7524 u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z1074,(R Z4935 u76 76),Z1074,Z1074⟩,⟨(R Z1892 u38 38),Z5830,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6954 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z259,Z3829,Z7688,Z259⟩,⟨Z1200,Z5086,Z1200,Z1200⟩,⟨Z2150,(R Z6150 u10 10),Z2150,Z2150⟩,⟨(R u127 Z3051 127),(R (R Z7090 u10 10) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z590 u4 4),Z4310,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1425,Z5319,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,(R Z7170 u10 10),Z3199,Z3199⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4794 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5489 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2666 36),Z6623,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3318,(R Z7270 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R Z7561 u88 88),(R u65 Z29 65)⟩,⟨Z1090,(R Z4961 u76 76),Z1090,Z1090⟩,⟨(R u102 Z1960 102),Z5855,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2884,(R Z6985 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R Z7734 u104 104),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),Z5140,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2237 u111 111),(R Z6190 u82 82),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3094,(R Z7108 u10 10),Z3094,Z3094⟩⟩,⟨⟨Z691,(R Z4665 u106 106),Z691,Z691⟩,⟨Z1478,Z5361,Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z6451,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3219,(R Z7201 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4833 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1645,Z5626,Z1645,Z1645⟩,⟨Z2700,Z6675,Z2700,Z2700⟩,⟨Z3399,Z7338,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,Z7632,(R u1 Z104 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5010 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2015,Z6038,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z7034,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3984 u72 72),Z7765,(R u65 Z434 65)⟩,⟨Z1343,Z5185,Z1343,Z1343⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6226 u82 82),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3114,(R Z7126 u10 10),Z3114,Z3114⟩⟩,⟨⟨Z711,(R (R Z4748 u72 72) u76 76),Z711,Z711⟩,⟨Z1504,Z5403,Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6534,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3241 63),(R Z7224 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z967,(R Z4858 u72 72),Z967,Z967⟩,⟨(R u36 Z1726 36),Z5705,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2753,(R Z6898 u10 10),Z2753,Z2753⟩,⟨Z3467,(R Z7400 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3746,Z7662,(R u1 Z200 1)⟩,⟨Z1184,(R Z5048 u76 76),Z1184,Z1184⟩,⟨Z2109,Z6091,Z2109,Z2109⟩,⟨(R Z3012 u106 106),(R Z7055 u10 10),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z512,(R Z4110 u76 76),(R Z7824 u104 104),Z512⟩,⟨(R u26 Z1395 26),Z5221,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z7151 u10 10),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4769 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1528,(R Z5447 u106 106),Z1528,Z1528⟩,⟨(R u49 Z2610 49),Z6571,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3266 63),(R Z7244 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4895 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u36 Z1819 36),Z5742,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2792,(R Z6925 u104 104),Z2792,Z2792⟩,⟨Z3547,(R Z7454 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R (R Z7532 u88 88) u104 104),(R u1 Z12 1)⟩,⟨Z1078,(R Z4940 u76 76),Z1078,Z1078⟩,⟨Z1897,Z5837,Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6960,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3854,Z7695,(R Z272 u38 38)⟩,⟨Z1207,Z5091,Z1207,Z1207⟩,⟨Z2205,(R Z6159 u10 10),Z2205,Z2205⟩,⟨(R u127 Z3062 127),(R (R Z7094 u10 10) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4364,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5325,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6387 u88 88),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3203,(R Z7176 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z761 15),(R Z4800 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5496,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2680,(R Z6635 u104 104),Z2680,Z2680⟩,⟨Z3324,(R (R Z7276 u82 82) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,Z7567,(R u65 Z34 65)⟩,⟨Z1094,(R Z4980 u76 76),Z1094,Z1094⟩,⟨(R u102 Z1970 102),Z5866,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2907 u88 88),(R Z6994 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3879,(R Z7741 u104 104),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),Z5146,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2242,(R Z6199 u82 82),Z2242,Z2242⟩,⟨Z3099,(R Z7113 u10 10),Z3099,Z3099⟩⟩,⟨⟨Z695,Z4725,Z695,Z695⟩,⟨Z1482,Z5367,Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z6466 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3223,(R (R Z7205 u82 82) u88 88),Z3223,Z3223⟩⟩,⟨⟨Z922,(R Z4838 u72 72),Z922,Z922⟩,⟨Z1655,Z5644,Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z6695,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3436,Z7359,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,Z7642,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,(R Z5031 u76 76),Z1153,Z1153⟩,⟨(R (R Z2024 u104 104) u111 111),Z6058,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2956 113),(R (R Z7040 u10 10) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4008 u72 72),(R Z7779 u104 104),(R u65 Z446 65)⟩,⟨Z1366,Z5197,Z1366,Z1366⟩,⟨Z2318,Z6234,Z2318,Z2318⟩,⟨Z3118,(R Z7131 u10 10),Z3118,Z3118⟩⟩,⟨⟨Z716,(R Z4752 u72 72),Z716,Z716⟩,⟨Z1508,Z5411,Z1508,Z1508⟩,⟨(R u49 Z2551 49),(R Z6542 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3249 127),(R Z7229 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z972,(R Z4880 u72 72),Z972,Z972⟩,⟨Z1765,Z5727,Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R (R Z6903 u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3493,(R Z7410 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3771,(R Z7671 u104 104),(R u65 Z221 65)⟩,⟨Z1188,(R Z5056 u76 76),Z1188,Z1188⟩,⟨(R Z2131 u106 106),(R Z6110 u10 10),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7068 u10 10) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z529 15),Z4190,Z7833,(R u15 Z529 15)⟩,⟨Z1401,Z5266,Z1401,Z1401⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6323 u104 104),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3162 127),(R (R Z7156 u10 10) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4778 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1535,Z5456,Z1535,Z1535⟩,⟨(R u113 Z2624 113),Z6583,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3273 63),(R Z7248 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z1038,(R Z4902 u72 72),Z1038,Z1038⟩,⟨(R u36 Z1824 36),Z5750,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u102 Z2796 102),Z6934,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3569,(R Z7490 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7538 u88 88),(R u65 Z21 65)⟩,⟨Z1082,(R Z4949 u76 76),Z1082,Z1082⟩,⟨(R u102 Z1905 102),(R Z5842 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2866,Z6973,Z2866,Z2866⟩⟩,⟨⟨(R u102 Z283 102),Z3860,Z7703,(R u102 Z283 102)⟩,⟨(R u26 Z1238 26),Z5101,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2215,(R Z6166 u10 10),Z2215,Z2215⟩,⟨Z3073,(R Z7098 u10 10),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z646 79),Z4541,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5345 u106 106),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6399 u88 88),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3211,(R Z7190 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z787 79),(R Z4807 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨Z2688,(R Z6646 u104 104),Z2688,Z2688⟩,⟨Z3375,(R Z7287 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7581 u104 104),(R u1 Z45 1)⟩,⟨Z1111,(R Z4989 u76 76),Z1111,Z1111⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5883 u10 10),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7005,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z369,Z3883,(R Z7753 u104 104),Z369⟩,⟨(R u26 Z1299 26),Z5167,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u36 Z2250 36),(R Z6210 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3106,(R Z7118 u10 10),Z3106,Z3106⟩⟩,⟨⟨Z703,(R (R Z4736 u72 72) u76 76),Z703,Z703⟩,⟨Z1495,(R Z5390 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2537 113),Z6490,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3227,(R (R Z7211 u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z949,(R Z4847 u72 72),Z949,Z949⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5660,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),Z6711,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,(R Z7380 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7647,(R u65 Z130 65)⟩,⟨Z1168,(R (R Z5037 u76 76) u106 106),Z1168,Z1168⟩,⟨(R u36 Z2036 36),Z6067,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2966,(R (R Z7044 u10 10) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),(R Z4042 u72 72),Z7788,(R u65 Z452 65)⟩,⟨Z1381,Z5206,Z1381,Z1381⟩,⟨Z2328,Z6255,Z2328,Z2328⟩,⟨Z3122,(R Z7135 u10 10),Z3122,Z3122⟩⟩,⟨⟨Z720,(R Z4757 u72 72),Z720,Z720⟩,⟨(R u26 Z1513 26),Z5431,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2572 113),Z6555,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3254 127),(R Z7236 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z979,(R (R Z4884 u72 72) u106 106),Z979,Z979⟩,⟨Z1791,(R Z5732 u106 106),Z1791,Z1791⟩,⟨(R Z2778 u38 38),(R Z6908 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3500,Z7434,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3795,Z7677,(R u65 Z232 65)⟩,⟨Z1192,Z5075,Z1192,Z1192⟩,⟨Z2137,(R Z6126 u10 10),Z2137,Z2137⟩,⟨(R u63 Z3024 63),(R Z7081 u10 10),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4264,Z7849,(R u79 Z555 79)⟩,⟨(R u26 Z1407 26),(R Z5297 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2382 102),(R Z6350 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3166 127),(R Z7160 u10 10),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4783 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1542,Z5461,Z1542,Z1542⟩,⟨(R u113 Z2635 113),Z6594,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3294 127),(R Z7255 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z1051,(R Z4910 u76 76),Z1051,Z1051⟩,⟨(R u36 Z1832 36),(R Z5818 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2806,(R Z6939 u104 104),Z2806,Z2806⟩,⟨Z3578,(R (R Z7505 u88 88) u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z7551 u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z1086,(R Z4954 u76 76),Z1086,Z1086⟩,⟨(R u102 Z1956 102),(R Z5850 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2875,Z6980,Z2875,Z2875⟩⟩,⟨⟨(R u102 Z293 102),Z3864,(R Z7717 u104 104),(R u102 Z293 102)⟩,⟨Z1280,(R Z5131 u106 106),Z1280,Z1280⟩,⟨Z2224,(R (R Z6178 u82 82) u88 88),Z2224,Z2224⟩,⟨Z3087,(R Z7104 u10 10),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),Z4546,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1469,Z5350,Z1469,Z1469⟩,⟨(R u49 Z2519 49),(R Z6422 u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3215,(R (R Z7195 u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4812 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,Z5602,Z1629,Z1629⟩,⟨(R Z2696 u100 100),Z6655,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3393,(R Z7292 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,Z7596,(R u65 Z66 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5004 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z1978,Z5943,Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z7020 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z378 u4 4),(R (R Z3975 u72 72) u76 76),Z7759,(R Z378 u4 4)⟩,⟨(R u26 (R Z1309 u10 10) 26),(R Z5175 u106 106),(R u26 (R Z1309 u10 10) 26),(R u26 (R Z1309 u10 10) 26)⟩,⟨(R u36 Z2257 36),(R Z6218 u82 82),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3110,(R Z7122 u10 10),Z3110,Z3110⟩⟩,⟨⟨Z707,(R (R Z4743 u72 72) u76 76),Z707,Z707⟩,⟨Z1500,(R Z5398 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R Z6507 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3233 63),(R Z7215 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z960,(R Z4853 u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5690 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6888 u10 10),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,Z7395,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3739,Z7655,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R Z5042 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6079,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u26 Z2981 26),(R (R Z7049 u10 10) u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4064 u76 76),Z7794,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1390,Z5211,Z1390,Z1390⟩,⟨(R Z2345 u111 111),Z6286,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3126 63),(R Z7141 u10 10),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4765 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 Z1517 26),Z5440,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2594,Z6563,Z2594,Z2594⟩,⟨(R u127 Z3261 127),(R Z7240 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z988,(R Z4889 u72 72),Z988,Z988⟩,⟨(R Z1813 u100 100),(R Z5737 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2787 102),(R Z6914 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3524,Z7442,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3813,Z7681,(R u65 Z239 65)⟩,⟨Z1196,(R Z5081 u106 106),Z1196,Z1196⟩,⟨Z2142,(R (R Z6142 u10 10) u104 104),Z2142,Z2142⟩,⟨Z3042,(R (R Z7085 u10 10) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4301,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨Z1411,Z5312,Z1411,Z1411⟩,⟨(R u112 Z2390 112),(R Z6363 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3194,(R Z7165 u10 10),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z749 79),(R Z4788 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1549 u90 90),Z5485,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u36 Z2655 36),(R Z6603 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7261 u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z1063,(R Z4921 u76 76),Z1063,Z1063⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5825,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u127 Z2834 127),Z6945,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3593,(R Z7519 u88 88),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z7526 u88 88),(R u1 Z6 1)⟩,⟨Z1075,(R Z4936 u76 76),Z1075,Z1075⟩,⟨(R Z1893 u38 38),Z5831,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6956 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z3830,(R Z7690 u104 104),Z261⟩,⟨Z1201,Z5087,Z1201,Z1201⟩,⟨Z2153,(R Z6151 u10 10),Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R (R Z7091 u10 10) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4312,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨Z1427,(R Z5320 u106 106),Z1427,Z1427⟩,⟨(R u112 Z2492 112),(R (R Z6374 u88 88) u104 104),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3200,(R Z7171 u10 10),Z3200,Z3200⟩⟩,⟨⟨Z758,(R Z4796 u72 72),Z758,Z758⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5491 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2667 36),Z6627,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3319,(R (R Z7273 u82 82) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7563 u88 88),(R u65 Z30 65)⟩,⟨Z1091,(R Z4963 u76 76),Z1091,Z1091⟩,⟨(R u102 Z1967 102),Z5856,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2886,Z6989,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z340 79),Z3875,Z7736,(R u79 Z340 79)⟩,⟨Z1287,(R Z5141 u106 106),Z1287,Z1287⟩,⟨(R Z2238 u111 111),(R Z6194 u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3095,(R Z7109 u10 10),Z3095,Z3095⟩⟩,⟨⟨(R Z692 u10 10),(R Z4667 u106 106),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1479,Z5362,Z1479,Z1479⟩,⟨(R u113 Z2528 113),Z6454,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3220,(R (R Z7202 u82 82) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u26 Z875 26),(R Z4835 u72 72),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1648,(R Z5635 u106 106),Z1648,Z1648⟩,⟨(R u49 Z2701 49),Z6679,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3432,Z7340,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R Z7636 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R Z5011 u76 76),Z1129,Z1129⟩,⟨Z2016,Z6042,Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z7036,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3986 u72 72),Z7766,(R u65 Z437 65)⟩,⟨Z1355,Z5190,Z1355,Z1355⟩,⟨Z2295,(R Z6227 u82 82),Z2295,Z2295⟩,⟨Z3115,(R Z7127 u10 10),Z3115,Z3115⟩⟩,⟨⟨Z713,(R (R Z4749 u72 72) u76 76),Z713,Z713⟩,⟨(R u26 Z1505 26),Z5405,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2548 49),Z6535,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3242 63),(R Z7226 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z969,(R (R Z4876 u72 72) u106 106),Z969,Z969⟩,⟨(R Z1737 u38 38),Z5706,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2755,(R Z6899 u10 10),Z2755,Z2755⟩,⟨Z3488,(R (R Z7404 u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,(R Z7667 u104 104),(R u1 Z201 1)⟩,⟨Z1185,(R Z5049 u76 76),Z1185,Z1185⟩,⟨Z2121,Z6095,Z2121,Z2121⟩,⟨(R Z3013 u90 90),(R Z7057 u10 10),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4112 u76 76),(R Z7830 u104 104),(R u15 Z518 15)⟩,⟨(R u26 Z1397 26),Z5260,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2367,Z6311,Z2367,Z2367⟩,⟨(R u127 Z3152 127),(R (R Z7152 u10 10) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4773 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1529,Z5451,Z1529,Z1529⟩,⟨(R u113 Z2621 113),(R Z6574 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3268 63),(R Z7245 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z4896 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u36 Z1820 36),Z5744,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u102 Z2793 102),Z6929,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3563,Z7459,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7534 u88 88),(R u1 Z18 1)⟩,⟨Z1079,(R Z4941 u76 76),Z1079,Z1079⟩,⟨(R u102 Z1899 102),(R Z5838 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,Z6969,Z2855,Z2855⟩⟩,⟨⟨(R Z273 u38 38),Z3855,(R Z7698 u104 104),(R Z273 u38 38)⟩,⟨Z1208,(R Z5095 u106 106),Z1208,Z1208⟩,⟨Z2211,(R Z6162 u10 10),Z2211,Z2211⟩,⟨(R u127 Z3063 127),(R Z7095 u10 10),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4426,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1442 u90 90),Z5326,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6390 u88 88),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3208,(R Z7177 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z763 15),(R Z4801 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5500,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2682,(R Z6638 u104 104),Z2682,Z2682⟩,⟨Z3325,(R (R Z7277 u82 82) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7571 u104 104),Z35⟩,⟨Z1095,(R (R Z4984 u76 76) u106 106),Z1095,Z1095⟩,⟨(R (R u102 Z1971 102) u104 104),Z5867,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6998,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R Z7749 u104 104),(R u79 Z346 79)⟩,⟨(R u26 Z1293 26),Z5147,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u36 Z2244 36),(R Z6202 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3100,(R Z7115 u10 10),Z3100,Z3100⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4733 u72 72) u76 76),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1490,Z5370,Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z6467 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3224,(R (R Z7206 u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z939,(R (R Z4842 u72 72) u106 106),Z939,Z939⟩,⟨(R Z1656 u88 88),Z5650,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),Z6699,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,Z7360,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7643,(R u65 Z126 65)⟩,⟨Z1154,(R Z5033 u76 76),Z1154,Z1154⟩,⟨(R (R Z2025 u104 104) u111 111),Z6062,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),(R (R Z7041 u10 10) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4024 u72 72) u106 106),(R Z7780 u104 104),(R u65 Z447 65)⟩,⟨Z1369,Z5200,Z1369,Z1369⟩,⟨Z2319,Z6242,Z2319,Z2319⟩,⟨Z3119,(R Z7132 u10 10),Z3119,Z3119⟩⟩,⟨⟨Z717,(R Z4753 u72 72),Z717,Z717⟩,⟨Z1510,Z5415,Z1510,Z1510⟩,⟨(R u113 Z2568 113),(R Z6543 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z974,(R Z4881 u72 72),Z974,Z974⟩,⟨(R u36 Z1770 36),Z5729,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2775,(R Z6905 u82 82),Z2775,Z2775⟩,⟨Z3495,(R Z7427 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3773,(R Z7672 u104 104),(R u65 Z225 65)⟩,⟨Z1189,Z5057,Z1189,Z1189⟩,⟨(R Z2133 u106 106),(R (R Z6114 u10 10) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7069 u10 10),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4254,Z7836,(R u15 Z531 15)⟩,⟨Z1404,Z5267,Z1404,Z1404⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6335,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u127 Z3163 127),(R (R Z7157 u10 10) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4779 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1536,(R Z5457 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2632 113),Z6585,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1044,(R Z4903 u72 72),Z1044,Z1044⟩,⟨(R u36 Z1826 36),Z5751,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u102 Z2798 102),Z6935,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3572,(R Z7501 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R (R Z7547 u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z1083,(R Z4950 u76 76),Z1083,Z1083⟩,⟨Z1912,(R Z5844 u106 106),Z1912,Z1912⟩,⟨Z2871,(R Z6975 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z290,Z3861,(R Z7713 u104 104),Z290⟩,⟨(R u26 Z1242 26),Z5124,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2217,(R Z6167 u10 10),Z2217,Z2217⟩,⟨Z3082,(R (R Z7100 u10 10) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z647 79),Z4542,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,Z5346,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6410,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3212,(R Z7191 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4808 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1617,Z5508,Z1617,Z1617⟩,⟨Z2691,(R Z6647 u104 104),Z2691,Z2691⟩,⟨Z3378,(R Z7288 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,Z7586,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1112,(R Z4991 u76 76),Z1112,Z1112⟩,⟨(R u102 Z1975 102),Z5907,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2912,Z7006,Z2912,Z2912⟩⟩,⟨⟨(R Z374 u4 4),Z3884,Z7754,(R Z374 u4 4)⟩,⟨(R u26 Z1301 26),Z5169,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u36 Z2251 36),(R Z6211 u82 82),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3107,(R Z7119 u10 10),Z3107,Z3107⟩⟩,⟨⟨Z704,(R (R Z4738 u72 72) u76 76),Z704,Z704⟩,⟨Z1496,Z5392,Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6494,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3228,(R (R Z7212 u82 82) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z950,(R Z4848 u72 72),Z950,Z950⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z6884 u10 10) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3454,(R Z7381 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z3724,Z7649,(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨Z1171,(R (R Z5039 u76 76) u106 106),Z1171,Z1171⟩,⟨(R u36 Z2037 36),Z6070,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u26 Z2972 26),(R (R (R Z7046 u10 10) u82 82) u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z455,(R Z4044 u72 72),Z7789,Z455⟩,⟨Z1382,Z5207,Z1382,Z1382⟩,⟨Z2338,Z6262,Z2338,Z2338⟩,⟨Z3123,(R Z7136 u10 10),Z3123,Z3123⟩⟩,⟨⟨Z721,(R Z4760 u72 72),Z721,Z721⟩,⟨Z1514,Z5432,Z1514,Z1514⟩,⟨(R u113 Z2573 113),Z6558,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3256 127),(R Z7237 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z981,(R (R Z4886 u72 72) u106 106),Z981,Z981⟩,⟨Z1808,(R Z5733 u106 106),Z1808,Z1808⟩,⟨(R Z2779 u38 38),(R (R Z6910 u82 82) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3501,Z7435,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3799,Z7678,(R u65 Z233 65)⟩,⟨Z1193,Z5076,Z1193,Z1193⟩,⟨Z2138,(R Z6130 u10 10),Z2138,Z2138⟩,⟨(R u63 Z3025 63),(R (R Z7082 u10 10) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4270,Z7852,(R u79 Z556 79)⟩,⟨(R u26 Z1408 26),Z5304,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2383 102),(R Z6354 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3175,(R Z7162 u10 10),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z745 79),(R Z4784 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1546,Z5462,Z1546,Z1546⟩,⟨(R u113 Z2636 113),Z6595,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),(R Z7256 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z1052,(R (R Z4914 u76 76) u106 106),Z1052,Z1052⟩,⟨(R u36 Z1835 36),(R Z5820 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u63 Z2814 63),Z6941,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,(R Z7507 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R Z7558 u88 88),(R u65 Z26 65)⟩,⟨Z1087,(R Z4955 u76 76),Z1087,Z1087⟩,⟨(R u102 Z1957 102),(R Z5851 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2878,Z6982,Z2878,Z2878⟩⟩,⟨⟨(R Z294 u72 72),Z3866,Z7724,(R Z294 u72 72)⟩,⟨(R Z1282 u90 90),Z5135,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2230,(R Z6182 u82 82),Z2230,Z2230⟩,⟨Z3091,(R Z7105 u10 10),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z660 79),Z4548,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1470,Z5351,Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R Z6423 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3216,(R Z7197 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4826 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1630,Z5605,Z1630,Z1630⟩,⟨(R Z2697 u100 100),Z6659,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3394,Z7297,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,Z7604,(R u65 Z68 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5005 u76 76) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z1998,(R Z6030 u10 10),Z1998,Z1998⟩,⟨(R u113 Z2940 113),(R Z7021 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,(R Z3978 u72 72),Z7760,Z406⟩,⟨(R u26 Z1310 26),(R Z5176 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2258,(R Z6219 u82 82),Z2258,Z2258⟩,⟨Z3111,(R Z7123 u10 10),Z3111,Z3111⟩⟩,⟨⟨Z708,(R (R (R Z4744 u72 72) u76 76) u106 106),Z708,Z708⟩,⟨(R u26 Z1501 26),(R Z5400 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2544 49),Z6522,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3235 63),(R Z7216 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z964,(R Z4854 u72 72),Z964,Z964⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5691 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6889 u10 10),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,Z7396,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100),Z3741,Z7657,(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z5044 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z6083,Z2083,Z2083⟩,⟨(R u26 Z2984 26),(R (R Z7050 u10 10) u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4080 u76 76),Z7795,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1392,(R Z5215 u106 106),Z1392,Z1392⟩,⟨Z2348,Z6289,Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R Z7142 u10 10),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4766 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1518 26),Z5441,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2597 49),Z6566,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7241 u82 82) u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4891 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1814 u100 100),Z5738,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2789 102),(R Z6915 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3536,Z7444,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z244,Z3817,Z7685,Z244⟩,⟨Z1197,Z5082,Z1197,Z1197⟩,⟨Z2144,(R (R Z6143 u10 10) u104 104),Z2144,Z2144⟩,⟨(R u127 Z3045 127),(R (R Z7086 u10 10) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u10 10),Z4302,(R (R Z587 u4 4) u10 10),(R (R Z587 u4 4) u10 10)⟩,⟨Z1412,Z5314,Z1412,Z1412⟩,⟨(R u102 Z2394 102),(R Z6366 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3195,(R Z7166 u10 10),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z751 79),(R Z4791 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1550,Z5486,Z1550,Z1550⟩,⟨(R u36 Z2661 36),Z6607,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u127 Z3299 127),(R Z7262 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1070,(R Z4926 u76 76),Z1070,Z1070⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z6947 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3594,(R Z7520 u88 88),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7528 u88 88),(R u1 Z7 1)⟩,⟨Z1076,(R Z4937 u76 76),Z1076,Z1076⟩,⟨(R Z1894 u38 38),Z5835,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6957 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3831,Z7692,(R Z270 u38 38)⟩,⟨Z1202,Z5089,Z1202,Z1202⟩,⟨Z2157,(R Z6154 u10 10),Z2157,Z2157⟩,⟨(R u127 Z3057 127),(R (R Z7092 u10 10) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,Z4350,Z618,Z618⟩,⟨Z1429,Z5321,Z1429,Z1429⟩,⟨(R u112 Z2493 112),(R (R Z6375 u88 88) u104 104),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3201,(R Z7172 u10 10),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z759 15),(R Z4797 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5492 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2669,(R Z6630 u104 104),Z2669,Z2669⟩,⟨Z3320,(R (R Z7274 u82 82) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7564 u88 88),(R u65 Z31 65)⟩,⟨Z1092,(R Z4964 u76 76),Z1092,Z1092⟩,⟨(R u102 Z1968 102),Z5861,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2896,Z6990,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z341 79),Z3876,Z7738,(R u79 Z341 79)⟩,⟨(R u26 Z1289 26),Z5142,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2240 u111 111),(R Z6195 u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3096,(R (R Z7111 u10 10) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R Z693 u10 10),Z4697,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1480,Z5365,Z1480,Z1480⟩,⟨(R u113 Z2529 113),Z6458,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3221,(R (R Z7203 u82 82) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z887,(R Z4836 u72 72),Z887,Z887⟩,⟨(R Z1653 u88 88),(R Z5636 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2705 49),Z6683,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3433,(R Z7355 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,Z7638,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R (R Z5029 u76 76) u106 106),Z1130,Z1130⟩,⟨Z2019,(R Z6046 u88 88),Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R (R Z7038 u10 10) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3988 u72 72),Z7767,(R u65 Z440 65)⟩,⟨Z1362,Z5191,Z1362,Z1362⟩,⟨Z2300,(R Z6230 u82 82),Z2300,Z2300⟩,⟨Z3116,(R Z7128 u10 10),Z3116,Z3116⟩⟩,⟨⟨Z714,(R (R Z4750 u72 72) u76 76),Z714,Z714⟩,⟨(R u26 Z1506 26),Z5409,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2549 49),Z6538,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),(R Z7227 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z970,(R Z4877 u72 72),Z970,Z970⟩,⟨(R u102 Z1757 102),(R Z5725 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2764,(R Z6900 u10 10),Z2764,Z2764⟩,⟨Z3489,(R Z7406 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3763,(R Z7668 u104 104),(R u1 Z212 1)⟩,⟨Z1186,(R Z5054 u76 76),Z1186,Z1186⟩,⟨Z2125,(R (R Z6102 u10 10) u82 82),Z2125,Z2125⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7066 u10 10),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4126,(R Z7831 u104 104),(R u15 Z519 15)⟩,⟨(R u26 Z1398 26),(R Z5261 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6314,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3153 127),(R (R Z7154 u10 10) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4776 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1530,Z5452,Z1530,Z1530⟩,⟨(R u113 Z2622 113),(R Z6575 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3269 63),(R Z7246 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1023,(R Z4897 u72 72),Z1023,Z1023⟩,⟨(R u36 Z1821 36),Z5745,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2794,Z6930,Z2794,Z2794⟩,⟨Z3564,(R Z7471 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7535 u88 88),(R u65 Z19 65)⟩,⟨Z1080,(R Z4944 u76 76),Z1080,Z1080⟩,⟨(R u102 Z1900 102),(R Z5840 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,Z6971,Z2859,Z2859⟩⟩,⟨⟨Z281,Z3858,Z7700,Z281⟩,⟨Z1235,Z5099,Z1235,Z1235⟩,⟨Z2212,(R Z6163 u10 10),Z2212,Z2212⟩,⟨Z3068,(R Z7096 u10 10),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),Z4450,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5341,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6394 u88 88),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3209,(R Z7185 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z764 15),(R Z4802 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5501,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2684,(R Z6639 u104 104),Z2684,Z2684⟩,⟨Z3326,(R Z7284 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7573,(R u1 Z41 1)⟩,⟨Z1096,(R Z4986 u76 76),Z1096,Z1096⟩,⟨(R (R u102 Z1972 102) u104 104),Z5868,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6999,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z349 u72 72),Z3881,(R Z7751 u104 104),(R Z349 u72 72)⟩,⟨(R u26 Z1295 26),(R Z5165 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2245,(R (R Z6206 u82 82) u104 104),Z2245,Z2245⟩,⟨Z3101,(R Z7116 u10 10),Z3101,Z3101⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4734 u72 72) u76 76),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1491,Z5371,Z1491,Z1491⟩,⟨(R u113 Z2533 113),Z6474,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3225,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z940,(R Z4844 u72 72),Z940,Z940⟩,⟨(R Z1657 u88 88),Z5651,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),Z6703,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3439,Z7361,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R Z7645 u104 104),(R u65 Z127 65)⟩,⟨Z1155,(R Z5035 u76 76),Z1155,Z1155⟩,⟨(R (R Z2027 u104 104) u111 111),Z6063,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2961,(R (R Z7042 u10 10) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R Z4038 u72 72),(R Z7781 u104 104),(R u65 Z449 65)⟩,⟨Z1370,(R Z5201 u106 106),Z1370,Z1370⟩,⟨Z2326,Z6246,Z2326,Z2326⟩,⟨Z3120,(R Z7133 u10 10),Z3120,Z3120⟩⟩,⟨⟨Z718,(R Z4755 u72 72),Z718,Z718⟩,⟨(R u26 Z1511 26),Z5416,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2569 113),Z6547,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3252 127),(R Z7233 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z975,(R Z4882 u72 72),Z975,Z975⟩,⟨(R u36 Z1771 36),Z5730,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2776 u38 38),(R Z6906 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3496,Z7429,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3774,Z7673,(R u65 Z226 65)⟩,⟨Z1190,Z5071,Z1190,Z1190⟩,⟨(R Z2134 u106 106),(R Z6118 u10 10),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R Z7071 u10 10),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4256,Z7839,(R u79 Z550 79)⟩,⟨(R u26 Z1405 26),Z5289,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u112 Z2377 112),Z6339,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3164 127),(R Z7158 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4781 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1540,Z5458,Z1540,Z1540⟩,⟨(R u113 Z2633 113),Z6587,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),(R Z7252 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1046,(R Z4905 u76 76),Z1046,Z1046⟩,⟨(R u36 Z1829 36),Z5752,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u102 Z2799 102),Z6936,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3574,(R Z7502 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R (R Z7549 u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z1084,(R Z4951 u76 76),Z1084,Z1084⟩,⟨Z1923,(R Z5845 u106 106),Z1923,Z1923⟩,⟨Z2872,Z6977,Z2872,Z2872⟩⟩,⟨⟨(R u102 Z291 102),Z3862,(R Z7715 u104 104),(R u102 Z291 102)⟩,⟨Z1273,Z5125,Z1273,Z1273⟩,⟨Z2219,(R Z6170 u82 82),Z2219,Z2219⟩,⟨Z3085,(R Z7101 u10 10),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),Z4543,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1452,Z5347,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6411,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3213,(R Z7192 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4810 u72 72),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1627,Z5600,Z1627,Z1627⟩,⟨(R Z2694 u100 100),(R Z6650 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3380,(R Z7290 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3688,Z7587,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1122,(R (R Z4995 u76 76) u106 106),Z1122,Z1122⟩,⟨(R (R u102 Z1976 102) u104 104),Z5915,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2917 49),Z7007,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3886,Z7755,(R Z375 u4 4)⟩,⟨(R u26 Z1303 26),Z5170,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2252,(R Z6214 u82 82),Z2252,Z2252⟩,⟨Z3108,(R Z7120 u10 10),Z3108,Z3108⟩⟩,⟨⟨Z705,(R (R Z4739 u72 72) u76 76),Z705,Z705⟩,⟨Z1497,Z5394,Z1497,Z1497⟩,⟨Z2541,Z6502,Z2541,Z2541⟩,⟨Z3229,(R (R Z7213 u82 82) u88 88),Z3229,Z3229⟩⟩,⟨⟨Z951,(R Z4851 u72 72),Z951,Z951⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6886 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,(R Z7382 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),Z3733,Z7651,(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R (R Z5040 u76 76) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2040,(R Z6074 u104 104),Z2040,Z2040⟩,⟨Z2977,(R (R Z7047 u10 10) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4046 u72 72),Z7791,(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,Z5209,Z1388,Z1388⟩,⟨(R Z2343 u111 111),(R Z6267 u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3124,(R (R Z7138 u10 10) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z722,(R (R Z4761 u72 72) u106 106),Z722,Z722⟩,⟨Z1515,Z5435,Z1515,Z1515⟩,⟨(R u113 Z2575 113),Z6559,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3257 127),(R Z7238 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z983,(R (R Z4887 u72 72) u106 106),Z983,Z983⟩,⟨Z1809,(R Z5735 u106 106),Z1809,Z1809⟩,⟨Z2781,(R Z6912 u82 82),Z2781,Z2781⟩,⟨Z3517,(R Z7437 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3800,Z7679,(R u65 Z237 65)⟩,⟨Z1194,Z5077,Z1194,Z1194⟩,⟨Z2139,(R Z6131 u10 10),Z2139,Z2139⟩,⟨(R u63 Z3036 63),(R (R Z7083 u10 10) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4272,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1409 26),Z5310,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6358 u88 88),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3177,(R Z7163 u10 10),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),(R Z4786 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1547 u90 90),Z5463,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2645,Z6599,Z2645,Z2645⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7258 u82 82) u104 104),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z1053,(R Z4918 u76 76),Z1053,Z1053⟩,⟨(R u36 (R Z1842 u4 4) 36),(R Z5821 u106 106),(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R u63 Z2815 63),Z6943,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R Z7509 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R Z7559 u88 88),(R u65 Z27 65)⟩,⟨Z1088,(R Z4958 u76 76),Z1088,Z1088⟩,⟨(R u102 Z1958 102),(R Z5852 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2880,Z6983,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z308 15),Z3868,Z7729,(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),Z5136,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2231,(R Z6186 u82 82),Z2231,Z2231⟩,⟨Z3092,(R Z7106 u10 10),Z3092,Z3092⟩⟩,⟨⟨Z669,Z4626,Z669,Z669⟩,⟨Z1471,Z5352,Z1471,Z1471⟩,⟨(R u113 Z2525 113),Z6438,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,(R Z7199 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4827 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1631,Z5606,Z1631,Z1631⟩,⟨(R Z2698 u100 100),Z6663,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3395,(R Z7308 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R Z7617 u104 104),(R u65 Z70 65)⟩,⟨(R Z1126 u88 88),(R Z5006 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2001,(R Z6031 u10 10),Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z7029,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3980 u72 72),Z7761,(R u1 Z423 1)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z5177 u106 106),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u36 Z2262 36),(R Z6222 u82 82),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3112,(R Z7124 u10 10),Z3112,Z3112⟩⟩,⟨⟨Z709,(R (R Z4745 u72 72) u76 76),Z709,Z709⟩,⟨Z1502,(R Z5401 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2545 49),Z6523,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3237 63),(R Z7217 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z965,(R Z4856 u72 72),Z965,Z965⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5692 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6890 u10 10),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3463,Z7397,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100),Z3742,Z7658,(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100)⟩,⟨Z1181,(R Z5045 u76 76),Z1181,Z1181⟩,⟨Z2084,Z6087,Z2084,Z2084⟩,⟨Z2992,(R (R Z7051 u10 10) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4090 u76 76),Z7796,(R (R Z510 u90 90) u106 106)⟩,⟨Z1393,Z5219,Z1393,Z1393⟩,⟨Z2354,Z6290,Z2354,Z2354⟩,⟨(R u63 Z3128 63),(R Z7143 u10 10),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4767 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1519 26),Z5442,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2598 49),Z6567,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3264,(R Z7242 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z1005,(R Z4892 u72 72),Z1005,Z1005⟩,⟨(R Z1815 u100 100),Z5740,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2790,(R Z6916 u82 82),Z2790,Z2790⟩,⟨Z3538,Z7445,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z7686,Z247⟩,⟨Z1198,Z5083,Z1198,Z1198⟩,⟨Z2147,(R Z6146 u10 10),Z2147,Z2147⟩,⟨(R u127 Z3049 127),(R (R (R Z7088 u10 10) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z588 u10 10),Z4303,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1413,Z5315,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,(R Z7168 u10 10),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4792 u72 72) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1551 u90 90),Z5487,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u36 Z2664 36),Z6611,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7263 u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z1071,(R (R Z4930 u76 76) u106 106),Z1071,Z1071⟩,⟨Z1885,Z5827,Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R Z6948 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,(R Z7521 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z7530 u88 88),(R u1 Z8 1)⟩,⟨Z1077,(R Z4939 u76 76),Z1077,Z1077⟩,⟨(R Z1896 u38 38),Z5836,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6958 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3832,Z7694,(R Z271 u38 38)⟩,⟨Z1204,Z5090,Z1204,Z1204⟩,⟨(R Z2159 u10 10),(R Z6158 u10 10),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u127 Z3061 127),(R (R Z7093 u10 10) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4362,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1438,Z5324,Z1438,Z1438⟩,⟨(R u112 Z2496 112),(R Z6386 u88 88),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3202,(R (R Z7174 u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z760 15),(R Z4798 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5493 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R Z6631 u104 104),Z2678,Z2678⟩,⟨Z3322,(R (R Z7275 u82 82) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7565 u88 88),(R u65 Z32 65)⟩,⟨Z1093,(R Z4965 u76 76),Z1093,Z1093⟩,⟨(R u102 Z1969 102),Z5862,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2906 u104 104),Z6993,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3878,Z7740,(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),Z5145,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2241 u111 111),(R Z6198 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3097,(R Z7112 u10 10),Z3097,Z3097⟩⟩,⟨⟨(R Z694 u10 10),Z4699,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1481,(R Z5366 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2530 113),Z6459,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3222,(R (R Z7204 u82 82) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z917,(R Z4837 u72 72),Z917,Z917⟩,⟨(R Z1654 u88 88),Z5640,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),Z6691,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,Z7357,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3715,Z7640,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R Z5030 u76 76),Z1135,Z1135⟩,⟨Z2022,Z6050,Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R (R (R Z7039 u10 10) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4006 u72 72),(R Z7777 u104 104),(R u65 Z441 65)⟩,⟨Z1364,Z5193,Z1364,Z1364⟩,⟨Z2316,(R Z6231 u82 82),Z2316,Z2316⟩,⟨Z3117,(R (R Z7130 u10 10) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z715,(R Z4751 u72 72),Z715,Z715⟩,⟨(R u26 Z1507 26),Z5410,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2550 49),Z6539,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3248 127),(R Z7228 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z971,(R Z4878 u72 72),Z971,Z971⟩,⟨(R (R Z1762 u100 100) u106 106),Z5726,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2768,(R Z6902 u82 82),Z2768,Z2768⟩,⟨Z3491,(R Z7409 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3765,(R Z7670 u104 104),(R u1 Z213 1)⟩,⟨Z1187,(R Z5055 u76 76),Z1187,Z1187⟩,⟨(R Z2130 u106 106),(R Z6106 u10 10),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7067 u10 10),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4128,(R Z7832 u104 104),(R u15 Z524 15)⟩,⟨Z1400,Z5265,Z1400,Z1400⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6322 u104 104),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3154 127),(R (R Z7155 u10 10) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4777 u72 72) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1534,Z5453,Z1534,Z1534⟩,⟨(R u113 Z2623 113),Z6579,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3271 63),(R Z7247 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z1025,(R Z4901 u72 72),Z1025,Z1025⟩,⟨(R u36 Z1823 36),Z5746,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u102 Z2795 102),(R Z6932 u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3566,Z7486,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7536 u88 88),(R u65 Z20 65)⟩,⟨Z1081,(R (R Z4945 u76 76) u106 106),Z1081,Z1081⟩,⟨(R u102 Z1901 102),(R Z5841 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2863,Z6972,Z2863,Z2863⟩⟩,⟨⟨(R u102 Z282 102),Z3859,Z7702,(R u102 Z282 102)⟩,⟨(R u26 Z1236 26),Z5100,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2214,(R Z6165 u10 10),Z2214,Z2214⟩,⟨Z3071,(R Z7097 u10 10),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),Z4534,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5344,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6395 u88 88),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3210,(R (R Z7188 u82 82) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4806 u72 72) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5506,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2686,(R Z6643 u104 104),Z2686,Z2686⟩,⟨Z3372,(R Z7285 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z7577,(R u1 Z42 1)⟩,⟨Z1110,(R Z4988 u76 76),Z1110,Z1110⟩,⟨(R (R u102 Z1973 102) u104 104),Z5872,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7002 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z356,Z3882,(R Z7752 u104 104),Z356⟩,⟨(R u26 Z1297 26),Z5166,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2246,(R (R Z6207 u82 82) u104 104),Z2246,Z2246⟩,⟨Z3105,(R Z7117 u10 10),Z3105,Z3105⟩⟩,⟨⟨Z702,(R (R Z4735 u72 72) u76 76),Z702,Z702⟩,⟨Z1494,Z5372,Z1494,Z1494⟩,⟨(R u113 Z2534 113),Z6482,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3226,(R (R Z7210 u82 82) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z948,(R Z4846 u72 72),Z948,Z948⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),Z6707,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,(R Z7363 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,Z7646,(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5036 u76 76) u106 106),Z1167,Z1167⟩,⟨(R (R Z2028 u104 104) u111 111),Z6066,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2965,(R (R Z7043 u10 10) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4040 u72 72),Z7787,(R u65 Z450 65)⟩,⟨Z1371,Z5205,Z1371,Z1371⟩,⟨Z2327,Z6250,Z2327,Z2327⟩,⟨Z3121,(R Z7134 u10 10),Z3121,Z3121⟩⟩,⟨⟨Z719,(R Z4756 u72 72),Z719,Z719⟩,⟨(R u26 Z1512 26),Z5417,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2570 113),Z6551,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3253 127),(R Z7235 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z977,(R (R Z4883 u72 72) u106 106),Z977,Z977⟩,⟨(R u36 Z1772 36),Z5731,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2777 u38 38),(R Z6907 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3498,Z7431,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3794,Z7675,(R u65 Z227 65)⟩,⟨Z1191,Z5073,Z1191,Z1191⟩,⟨Z2135,(R Z6122 u10 10),Z2135,Z2135⟩,⟨(R u63 Z3019 63),(R Z7080 u10 10),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4262,Z7845,(R u79 Z551 79)⟩,⟨(R u26 Z1406 26),(R Z5296 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u112 Z2378 112),Z6342,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3165 127),(R Z7159 u10 10),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4782 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1541,Z5459,Z1541,Z1541⟩,⟨(R u113 Z2634 113),Z6591,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7254 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z1048,(R Z4906 u76 76),Z1048,Z1048⟩,⟨(R u36 Z1830 36),(R Z5817 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2801,Z6937,Z2801,Z2801⟩,⟨Z3575,(R Z7503 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7550 u88 88) u104 104),(R u65 Z24 65)⟩,⟨Z1085,(R Z4953 u76 76),Z1085,Z1085⟩,⟨(R u102 Z1955 102),(R Z5846 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2874,Z6979,Z2874,Z2874⟩⟩,⟨⟨(R u102 Z292 102),Z3863,(R Z7716 u104 104),(R u102 Z292 102)⟩,⟨Z1274,Z5127,Z1274,Z1274⟩,⟨Z2223,(R Z6174 u82 82),Z2223,Z2223⟩,⟨Z3086,(R Z7102 u10 10),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4544,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1468,Z5349,Z1468,Z1468⟩,⟨(R u49 Z2514 49),Z6414,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R Z7193 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1628,(R Z5601 u106 106),Z1628,Z1628⟩,⟨Z2695,(R Z6651 u104 104),Z2695,Z2695⟩,⟨Z3392,(R Z7291 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3694,(R Z7590 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4999 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z1977,Z5935,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z7019 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z377,(R (R Z3973 u72 72) u76 76),Z7758,Z377⟩,⟨(R u26 Z1306 26),(R Z5173 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u36 Z2256 36),(R Z6215 u82 82),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3109,(R (R Z7121 u10 10) u104 104),Z3109,Z3109⟩⟩,⟨⟨Z706,(R (R Z4740 u72 72) u76 76),Z706,Z706⟩,⟨Z1499,Z5395,Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z6506 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3232 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z952,(R (R Z4852 u72 72) u106 106),Z952,Z952⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5680 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z6887 u10 10) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,Z7389,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3738,(R Z7653 u104 104),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R Z1177 u88 88),(R (R Z5041 u76 76) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2049 36),(R Z6075 u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u26 Z2978 26),(R (R Z7048 u10 10) u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4048 u72 72),Z7793,(R (R Z507 u76 76) u106 106)⟩,⟨Z1389,Z5210,Z1389,Z1389⟩,⟨(R Z2344 u111 111),Z6282,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3125 63),(R Z7140 u10 10),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z723,(R Z4763 u72 72),Z723,Z723⟩,⟨Z1516,(R Z5436 u106 106),Z1516,Z1516⟩,⟨(R Z2593 u82 82),Z6562,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3259 127),(R Z7239 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z985,(R (R Z4888 u72 72) u106 106),Z985,Z985⟩,⟨(R Z1812 u100 100),(R Z5736 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2782 102),(R Z6913 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3519,Z7441,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3810,Z7680,(R u65 Z238 65)⟩,⟨Z1195,Z5080,Z1195,Z1195⟩,⟨Z2141,(R Z6135 u10 10),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R Z7084 u10 10) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4292,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1410 26),Z5311,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6362 u88 88),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3182,(R Z7164 u10 10),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z748 79),(R Z4787 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1548 u90 90),(R Z5481 u106 106),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2647,(R Z6602 u104 104),Z2647,Z2647⟩,⟨(R u127 Z3297 127),(R Z7260 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z1058,(R Z4919 u76 76),Z1058,Z1058⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5823,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u63 Z2826 63),Z6944,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3591,(R (R Z7515 u88 88) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7560 u88 88),(R u65 Z28 65)⟩,⟨Z1089,(R (R Z4959 u76 76) u106 106),Z1089,Z1089⟩,⟨(R u102 Z1959 102),Z5854,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2883,Z6984,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7730,(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),Z5137,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2236 u111 111),(R Z6187 u82 82),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3093,(R Z7107 u10 10),Z3093,Z3093⟩⟩,⟨⟨Z671,(R Z4654 u106 106),Z671,Z671⟩,⟨Z1473,Z5360,Z1473,Z1473⟩,⟨(R u113 Z2526 113),Z6439,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3218,(R Z7200 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4831 u72 72) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1644,Z5607,Z1644,Z1644⟩,⟨(R Z2699 u100 100),Z6667,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3397,(R Z7317 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z7631,Z88⟩,⟨(R Z1127 u82 82),(R Z5009 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2002,(R Z6034 u82 82),Z2002,Z2002⟩,⟨(R u113 Z2946 113),Z7032,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3982 u72 72),Z7762,(R u1 Z426 1)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z5178,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u112 Z2274 112),(R Z6223 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3113,(R Z7125 u10 10),Z3113,Z3113⟩⟩,⟨⟨Z710,(R (R Z4746 u72 72) u76 76),Z710,Z710⟩,⟨Z1503,(R Z5402 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6526,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3239 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z966,(R Z4857 u72 72),Z966,Z966⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨Z2750,(R Z6891 u10 10),Z2750,Z2750⟩,⟨Z3465,(R Z7399 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z194,Z3745,Z7659,Z194⟩,⟨Z1183,(R Z5046 u76 76),Z1183,Z1183⟩,⟨Z2104,Z6090,Z2104,Z2104⟩,⟨Z3002,(R (R Z7052 u10 10) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4102 u76 76),Z7812,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨Z2355,(R Z6294 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R Z7144 u10 10),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4768 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1520,Z5443,Z1520,Z1520⟩,⟨(R u49 Z2609 49),Z6570,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3265 63),(R Z7243 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4893 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,Z5741,Z1817,Z1817⟩,⟨(R u102 Z2791 102),Z6921,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3540,Z7451,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z258,Z3828,Z7687,Z258⟩,⟨Z1199,Z5085,Z1199,Z1199⟩,⟨Z2148,(R Z6147 u10 10),Z2148,Z2148⟩,⟨(R u127 Z3050 127),(R (R Z7089 u10 10) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z589 u4 4) u10 10),Z4304,(R (R Z589 u4 4) u10 10),(R (R Z589 u4 4) u10 10)⟩,⟨Z1414,Z5316,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6370 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,(R Z7169 u10 10),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z754 79),(R Z4793 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1552 u90 90),(R Z5488 u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2665,Z6619,Z2665,Z2665⟩,⟨Z3317,(R Z7264 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z1072,(R Z4934 u76 76),Z1072,Z1072⟩,⟨Z1886,Z5829,Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R (R Z6952 u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,(R Z7522 u88 88),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30630 ok30630)
