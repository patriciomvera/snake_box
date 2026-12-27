import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s33763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297594512916496) (lf 1044946171204288560) (lf 57349)) (node (lf 1548459) (lf 7896071250339426730030) (lf 1548459) (lf 1548459)) (node (lf 102158438020456222141603906) (lf 1004423674323501094) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681428) (lf 1044909887320621064) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1140973575) (lf 7895909104260166680592) (lf 8560280143281303289912) (lf 1140973575)) (node (lf 16443187349) (lf 9298167921729048674362) (lf 16443187349) (lf 16443187349)) (node (lf 991319) (lf 1044940129259290680) (lf 991319) (lf 991319)) (node (lf 1007711) (lf 909804095912099852) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 9298167898639304491024) (lf 9003002015344788996178) (lf 14429905047)) (node (lf 12953559197) (lf 8265123247394833252438) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 1062960569982378058) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490079) (lf 7453331363877431509012) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 864786790262095912) (lf 1826971) (lf 1826971)) (node (lf 6107553867) (lf 882782499154460684) (lf 6107553867) (lf 6107553867)) (node (lf 7584194667) (lf 9002758780282980319240) (lf 7584194667) (lf 7584194667)) (node (lf 3293523) (lf 1062940778772955174) (lf 3293523) (lf 3293523)))) (node (node (node (lf 106662426919046) (lf 13087211560) (lf 7231952437086679138354) (lf 106662426919046)) (node (lf 91277957943850287122169870) (lf 8265105211006091182126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 1062954526829281322) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 6936642381429482881036) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398541) (lf 6862972500923845558288) (lf 990895278289190972) (lf 44533509398541)) (node (lf 101717107859607) (lf 8265105220901695832128) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 1062972120223285308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 6789149498030877360148) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 6862972507520915324956) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 9298240000213807661152) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 1044950569250971730) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 7748542319452104507412) (lf 3244337) (lf 3244337))) (node (node (lf 6509830161) (lf 864793387331960872) (lf 6509830161) (lf 6509830161)) (node (lf 7315529803) (lf 1062926485121916940) (lf 7315529803) (lf 7315529803)) (node (lf 16175194319) (lf 909801896485978120) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 882798990822244394) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 954870336271843392) (lf 8707908135768241799218) (lf 13355835527)) (node (lf 35737416572945) (lf 7600923349557583544374) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433429) (lf 115455096930352) (lf 7852433429) (lf 7852433429)) (node (lf 16846250203) (lf 9002758782482003574796) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 8855274904083629555728) (lf 990899676335702084) (lf 1204243)) (node (lf 66524816023593) (lf 8265096221399022469198) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820701) (lf 1044942878508122180) (lf 6241820701) (lf 6241820701)) (node (lf 17249050865) (lf 9002776801278559600660) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736230924) (lf 7822284264148849655836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 1004410478170505224) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1099008059235991647) (lf 16040911047) (lf 16040911047)) (node (lf 3326269) (lf 9003056024455457079316) (lf 3326269) (lf 3326269))) (node (node (lf 100617059360903) (lf 981897974504865832) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315431437) (lf 882786897200971796) (lf 7315431437) (lf 7315431437)) (node (lf 111225344864161882050265136) (lf 9002812823478508863496) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3285391) (lf 990889780730806320) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476770955) (lf 1080981571400237142) (lf 9002893914660080746552) (lf 11476770955)) (node (lf 133602945163411) (lf 7600923351756606799930) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098995421161226388) (lf 1004411580500721714) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224719085) (lf 7231952416195958210572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5704491029) (lf 927820696129224720) (lf 990902974870585418) (lf 5704491029)) (node (lf 1548349) (lf 1080977168320561230) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 1004423676470984774) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3408145) (lf 7748434233061047418900) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 954848890963263516) (lf 270363) (lf 270363)) (node (lf 15503909063) (lf 666609717040283660) (lf 15503909063) (lf 15503909063)) (node (lf 16108036326) (lf 6789068426640514777096) (lf 16108036326) (lf 16108036326)) (node (lf 3211591) (lf 8117396146029278461990) (lf 3211591) (lf 3211591))) (node (node (lf 57728186064937) (lf 1080983764853276712) (lf 57728186064937) (lf 57728186064937)) (node (lf 1071978770998018190) (lf 1098959680724262932) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 8707709954294892953608) (lf 16577896691) (lf 16577896691)) (node (lf 3424633) (lf 909830483788398640) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548869) (lf 963877532305375248) (lf 120952453726256) (lf 548869)) (node (lf 15906201741) (lf 9298023799943902789678) (lf 15906201741) (lf 15906201741)) (node (lf 120410953392339) (lf 1098983323579875366) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 9002956938666584981512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956875) (lf 783705503087001616) (lf 9003056044246666379320) (lf 9731956875)) (node (lf 2007189) (lf 7896134310629814681664) (lf 2007189) (lf 2007189)) (node (lf 991329) (lf 1099000916973879352) (lf 991329) (lf 991329)) (node (lf 115457138689183988937637950) (lf 945832893065330700) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 466965) (lf 783712100156768284) (lf 466965) (lf 466965)) (node (lf 139101174472861) (lf 8855446079352376918102) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668512) (lf 115455096930384) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457321) (lf 8560136008302017871892) (lf 3457321) (lf 3457321))) (node (node (lf 1564815) (lf 1008901980485435432) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 909832137485139980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 7231889363602151653384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227993) (lf 9003056034351061729318) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1409392645) (lf 1080971124630487086) (lf 7231970451485188653106) (lf 1409392645)) (node (lf 131403384971431) (lf 8265123225404600696878) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820755) (lf 105015708942384) (lf 6241820755) (lf 6241820755)) (node (lf 8121131065) (lf 7748299120674179547148) (lf 8121131065) (lf 8121131065))) (node (node (lf 82209907429028706310520840) (lf 7895990169053459496976) (lf 8117513251714218213436) (lf 82209907429028706310520840)) (node (lf 9076653869361651925158) (lf 8265123235300205346880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 891820484734795844) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 8560036929110215540756) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 783712105122873372) (lf 14698373275) (lf 14698373275)) (node (lf 96716463925156082222497824) (lf 129755190755423) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258181) (lf 1098993765584724050) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 9002920916466635718676) (lf 3309875) (lf 3309875))) (node (node (lf 15100813469) (lf 102262634922024) (lf 15100813469) (lf 15100813469)) (node (lf 5033730061) (lf 1099000914021089292) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 1062924286098276360) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 909820588586516522) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 1080971125838446656) (lf 7453331383668640809016) (lf 7305658333200028598407)) (node (lf 11215908654132681310224) (lf 8855301946572114755638) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330785989) (lf 127556167467056) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926889558125) (lf 828739301008605196) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10134659219) (lf 7822284257551779889168) (lf 8117513256112264724548) (lf 10134659219)) (node (lf 12886417590) (lf 8043744299713359953998) (lf 12886417590) (lf 12886417590)) (node (lf 123709890978005) (lf 1062957271447494724) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248952513) (lf 882786895388868628) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 8855301932278463594524) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 74773166686216) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 6567671468958578475016) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 846767993437683750) (lf 3440961) (lf 3440961))) (node (node (lf 100067236438150) (lf 1135020364117164072) (lf 100067236438150) (lf 100067236438150)) (node (lf 12249124504285802479628) (lf 909808494965243924) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132507192107241) (lf 828737103596027912) (lf 132507192107241) (lf 132507192107241)) (node (lf 3482023) (lf 846777889042399280) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624500363) (lf 119859854639194) (lf 8117477220718175928376) (lf 13624500363)) (node (lf 1515699) (lf 8855301948771138011194) (lf 1515699) (lf 1515699)) (node (lf 5839151127) (lf 1062972119552196658) (lf 5839151127) (lf 5839151127)) (node (lf 139104664527037) (lf 8560117989505461846028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117108525670547) (lf 9298113855443775946768) (lf 8560280153176907939914) (lf 117108525670547)) (node (lf 68723839311901) (lf 8265105231896812109908) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 1062972120894373958) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 6936804515414115024916) (lf 3178773) (lf 3178773))) (node (node (lf 778267) (lf 8855401011470265925660) (lf 778267) (lf 778267)) (node (lf 8486466157489704943750) (lf 860280996711710732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 7748299118475156291592) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 7231970444888118886438) (lf 3391821) (lf 3391821))) (node (node (lf 1400875) (lf 123153356161064) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 122606686961702) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 7748515291257270468616) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 1044938474622779440) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 878301993364799516) (lf 1044950569250865200) (lf 286739)) (node (lf 15906349197) (lf 8855364992568851546158) (lf 15906349197) (lf 15906349197)) (node (lf 120410819158163) (lf 860288695306485802) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554908754132) (lf 8707908112678497615880) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 11745222795) (lf 927820693310341136) (lf 8117450201319434911804) (lf 11745222795)) (node (lf 31339772796951) (lf 927847084408291392) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 1004411581171810364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 1098955282677628940) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 927827290380107804) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 9298239994716249522262) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 127550328922192) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 882786896194338836) (lf 3244331) (lf 3244331))) (node (node (lf 270365) (lf 837769590141796392) (lf 270365) (lf 270365)) (node (lf 129207314768011) (lf 122604942393356) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554573168874) (lf 8560054936911655288840) (lf 138554573168874) (lf 138554573168874)) (node (lf 3440987) (lf 990885382684278826) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617319431) (lf 1080971125167358006) (lf 882803388868755506) (lf 2617319431)) (node (lf 1071961176664227982) (lf 1008901982096457774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 107758515421232) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 6567788564747913576460) (lf 8389615675) (lf 8389615675))) (node (node (lf 79724190736521) (lf 783705508053106704) (lf 8707908141265799938108) (lf 79724190736521)) (node (lf 1515577) (lf 8855446067257749012544) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 1004413780731969604) (lf 8389369947) (lf 8389369947)) (node (lf 8658067553) (lf 6567806583544469602324) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537050976269) (lf 819740902141902876) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194305118368) (lf 105012487651336) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 1062972122370768988) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 1062930883168305172) (lf 3473719) (lf 3473719))) (node (node (lf 1008911880453062800) (lf 963875879145439272) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6241787973) (lf 1004396185324437524) (lf 6241787973) (lf 6241787973)) (node (lf 1974385) (lf 7231925392399170682888) (lf 1974385) (lf 1974385)) (node (lf 3178857) (lf 1044928579018293290) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9731907719) (lf 1135014321366990912) (lf 8707709980683172020280) (lf 9731907719)) (node (lf 11289920813158002606098) (lf 8265069186607118663734) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 117112149942421) (lf 134148203995184) (lf 117112149942421) (lf 117112149942421)) (node (lf 68726792364093) (lf 76971183046668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 8855301925681393827856) (lf 9003002007648207601732) (lf 12013723795)) (node (lf 67623924949035) (lf 9298122896727891165262) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733455517) (lf 1099000917779185732) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 990873288056373268) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 7896134290838605381660) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 990866691188293640) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 7305541231908302716936) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 7231925408891845099558) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652230) (lf 116556286296104) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100949364644900102929432590) (lf 945837291984273428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507124990184) (lf 8707691939896383438856) (lf 132507124990184) (lf 132507124990184)) (node (lf 3195253) (lf 101160438923312) (lf 3195253) (lf 3195253)))) (node (node (node (lf 9887580933094851559428) (lf 1135030264486920288) (lf 945857082321141816) (lf 9887580933094851559428)) (node (lf 1466517) (lf 9298086856935755857978) (lf 1466517) (lf 1466517)) (node (lf 999917328870719638) (lf 882806688410271800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345000124) (lf 8117414146134136815628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 963849493148254224) (lf 1044950569250865232) (lf 1237015)) (node (lf 12953559227) (lf 8265123246295321624660) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 122609103142986) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 828743700665794580) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 9298140883638609985564) (lf 1319067) (lf 1319067)) (node (lf 15637979273) (lf 801717705861644300) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 747672308155727880) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 882796791798988838) (lf 3457359) (lf 3457359))) (node (node (lf 12550791339) (lf 138546787581992) (lf 12550791339) (lf 12550791339)) (node (lf 7584096337) (lf 1004403883113906214) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 8707754990291166740488) (lf 16309182643) (lf 16309182643)) (node (lf 3441021) (lf 107757508788272) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 1098999263142838320) (lf 1597575)) (node (lf 26941189349391) (lf 8265096203806836424750) (lf 26941189349391) (lf 26941189349391)) (node (lf 133605092909203) (lf 1004410480452206634) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 6272559594774731063308) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 1008885487810969616) (lf 909830484191166524) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 8855392024062220468288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 990895278490615868) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 8707908114877520871436) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 1008892084880736284) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 9298167939321234718810) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 134148203995216) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 8707745989688981749780) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 1008906378532012072) (lf 270353) (lf 270353)) (node (lf 1053962173196812426) (lf 1004423672578670604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 828737101985349640) (lf 7584210991) (lf 7584210991)) (node (lf 3244381) (lf 6936804527508742930474) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10134560903) (lf 963877535123947578) (lf 945853783786258482) (lf 10134560903)) (node (lf 62125695688745) (lf 1135002771931463726) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852499029) (lf 12818448432) (lf 7852499029) (lf 7852499029)) (node (lf 16980599003) (lf 7453232280287582666764) (lf 16980599003) (lf 16980599003))) (node (node (lf 79724123619464) (lf 7084387473004291375120) (lf 8560199085085080240196) (lf 79724123619464)) (node (lf 3825655849) (lf 9298239982621621616704) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 945863680263340100) (lf 8389402717) (lf 8389402717)) (node (lf 8658034753) (lf 765693305882492948) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127537679366701088780) (lf 8855274910680699322396) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 1004403881100640264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 1062977070374420584) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 9002956945263654748180) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 105561169854504) (lf 1368103) (lf 1368103)) (node (lf 6241787917) (lf 1004403881905946644) (lf 6241787917) (lf 6241787917)) (node (lf 62129722499121) (lf 7748434226463977652232) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309929) (lf 828760191729549360) (lf 3309929) (lf 3309929)))) (node (node (node (lf 5033271307) (lf 1008922877850550356) (lf 7748515317645549535288) (lf 5033271307)) (node (lf 16308953267) (lf 1008906380142968886) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 882810542271004722) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672121417788) (lf 1062926485121531916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 7896134284241535614992) (lf 8560199086184591867974) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 9298140911126400680014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 122608834707526) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211529) (lf 6936777493816350752788) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939732) (lf 9298086840443081441308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504384708614) (lf 1062924286098661384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 8117197971152999383048) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260741) (lf 6936804525309719674918) (lf 3260741) (lf 3260741))) (node (node (lf 31338833174537) (lf 1080981565829988392) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 1044916484390510612) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 846751502105542664) (lf 1990771) (lf 1990771)) (node (lf 3342709) (lf 1062950674377408560) (lf 3342709) (lf 3342709)))) (node (node (node (lf 10537279629) (lf 6420169578360718196752) (lf 1098979471933440056) (lf 10537279629)) (node (lf 12685090965) (lf 9298113878533520130106) (lf 12685090965) (lf 12685090965)) (node (lf 6510272597) (lf 105015709139000) (lf 6510272597) (lf 6510272597)) (node (lf 1056891) (lf 8117450174931155845132) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 981863891657768976) (lf 1098999263142838352) (lf 12282159251)) (node (lf 12685107357) (lf 9298167936022699835476) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 1004423676739420234) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 8707691946493453205524) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 9298239962830412316700) (lf 1826977) (lf 1826977)) (node (lf 127556637982856) (lf 1004403881369075724) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 7231871349203642138632) (lf 15772246187) (lf 15772246187)) (node (lf 3244369) (lf 891803991053746214) (lf 3244369) (lf 3244369))) (node (node (lf 15772115115) (lf 8855274920576303972398) (lf 15772115115) (lf 15772115115)) (node (lf 12396716473473078771728) (lf 1004411579695415334) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 68727597867093) (lf 8707773004689676255240) (lf 68727597867093) (lf 68727597867093)) (node (lf 3383707) (lf 108857020432432) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 878301992559493136) (lf 1062960569982206000) (lf 90117)) (node (lf 1400973) (lf 8265006131814288850990) (lf 1400973) (lf 1400973)) (node (lf 102157552558725185994768402) (lf 1044926379995160614) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272316500) (lf 1062924286098538504) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154255887) (lf 8855139796094808195088) (lf 8707854095871248138296) (lf 3154255887)) (node (lf 1548437) (lf 9298239979323086733370) (lf 1548437) (lf 1548437)) (node (lf 8120967253) (lf 1062954527768805432) (lf 8120967253) (lf 8120967253)) (node (lf 974959) (lf 8117477196528920117260) (lf 974959) (lf 974959))) (node (node (lf 188437) (lf 1080943083460100112) (lf 9003074072938827055186) (lf 188437)) (node (lf 16980123837) (lf 8855419057754612645974) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095008) (lf 1062972121162809418) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162407) (lf 846758099175309332) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 927837185984806952) (lf 1237135) (lf 1237135)) (node (lf 7181295691) (lf 1004410478438940684) (lf 7181295691) (lf 7181295691)) (node (lf 7584194661) (lf 765686706665242632) (lf 7584194661) (lf 7584194661)) (node (lf 3342675) (lf 1098969576328790054) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 878301994572759086) (lf 828760193340211250) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 8855401021365870575662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 1062972119015325738) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1112522164304265398) (lf 7231790286609372577804) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44533509398537) (lf 7084333429808762830864) (lf 1044938474622943292) (lf 44533509398537)) (node (lf 135802102669479) (lf 8855401031261475225664) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1098983325056270396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 6936723450620822208532) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 7084333436405832597532) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1135030259722158176) (lf 1564847) (lf 1564847)) (node (lf 133056612319426) (lf 1044957723190165586) (lf 133056612319426) (lf 133056612319426)) (node (lf 3162419) (lf 8117477200926966628372) (lf 3162419) (lf 3162419))) (node (node (lf 6510092321) (lf 954865381221548072) (lf 6510092321) (lf 6510092321)) (node (lf 5436432397) (lf 1062972117002059788) (lf 5436432397) (lf 5436432397)) (node (lf 16175194287) (lf 74772159791112) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 8560172049193664806954) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 963877535526600768) (lf 9003074055346641010738) (lf 11208417415)) (node (lf 62126769446953) (lf 7822284278442500816950) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045637) (lf 120959097602096) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 7231889365801174908940) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 837748703581650960) (lf 1044942872669454404) (lf 3422724115)) (node (lf 8120705081) (lf 8855392031758801862734) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 1044942872669577284) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050849) (lf 801722100888240148) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 7896071240443822080028) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 1004411577682149384) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1099008066416705644) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 9003074038853966594068) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 1008919572671741992) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628045) (lf 1004410478975811604) (lf 7315628045) (lf 7315628045)) (node (lf 111225898279995991998988336) (lf 6936804508817045258248) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3375473) (lf 1044932977064558640) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13624254603) (lf 117660831383638) (lf 891813886658396216) (lf 13624254603)) (node (lf 133603213598867) (lf 7822284280641524072506) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653250196) (lf 122607492530226) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304224719069) (lf 7453313345080875483148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46731190509573) (lf 9298086833846011674640) (lf 1044946171204337738) (lf 46731190509573)) (node (lf 35738222026781) (lf 9298239990318203011150) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 1044943972181205062) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457297) (lf 8117369114535909539860) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 9298113862040845713436) (lf 270351) (lf 270351)) (node (lf 14430036103) (lf 1004384090159480844) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 6936642379230459625480) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 8560118003799113007142) (lf 3227975) (lf 3227975))) (node (node (lf 57727649128457) (lf 119854821228584) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 1099000914557960212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 9002857859474782650376) (lf 16846332147) (lf 16846332147)) (node (lf 3449251) (lf 103359462211632) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 90119) (lf 1008913528579162128) (lf 127550328799280) (lf 90119)) (node (lf 1548429) (lf 7822347324439237607470) (lf 1548429) (lf 1548429)) (node (lf 133605092925651) (lf 1099000915765919782) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549875) (lf 8560280116893024223240) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 819734300642836496) (lf 9003074058645175894072) (lf 9731956871)) (node (lf 1098981675520901268) (lf 8043708263219759530048) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1549304248956272724) (lf 882810542942093372) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105595) (lf 990868890010124300) (lf 2105595) (lf 2105595))) (node (node (lf 466977) (lf 819740897712603164) (lf 466977) (lf 466977)) (node (lf 1548445) (lf 1008923972329013334) (lf 1548445) (lf 1548445)) (node (lf 843877) (lf 122609640030288) (lf 843877) (lf 843877)) (node (lf 3506473) (lf 8707709960891962720276) (lf 3506473) (lf 3506473))) (node (node (lf 1826959) (lf 1080959575597105192) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 909804096918732812) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177963) (lf 7305676339897124077576) (lf 16175177963) (lf 16175177963)) (node (lf 3277145) (lf 9003074048749571244070) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 878307492667850806) (lf 7748479285549995622450) (lf 4630618117)) (node (lf 855780147877691534) (lf 981880384332185646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933445) (lf 122607894986800) (lf 5704933445) (lf 5704933445)) (node (lf 8121032761) (lf 8117234002149041668108) (lf 8121032761) (lf 8121032761))) (node (node (lf 82209907429036952849072140) (lf 8043564121643404345360) (lf 8560280145480326545468) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 8855419045659984740416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 1004411581708681284) (lf 6510321755) (lf 6510321755)) (node (lf 2105473) (lf 8707610881700160389140) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 9297942725255005323292) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 860264503768612872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1099000918718709842) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 945837291111841812) (lf 3326259) (lf 3326259))) (node (node (lf 12953329809) (lf 1135009369000722472) (lf 12953329809) (lf 12953329809)) (node (lf 7315628107) (lf 860278798225293332) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 1098953083654111240) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 8707773023381373927466) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 105561169854499) (lf 846777890384609336) (lf 1122313)) (node (lf 11216124826914795094032) (lf 864791192066850870) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134705007206611) (lf 129755190755376) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329366109) (lf 846753699786522636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094675) (lf 7896071233846752313360) (lf 8707809066472044118084) (lf 10403094675)) (node (lf 1531963) (lf 8265105228598277226574) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 1062972120760156228) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248821441) (lf 891794094777827348) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682645) (lf 864776898415689756) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 122604673957896) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 6789032397843495747592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 882796790993518630) (lf 3473729) (lf 3473729))) (node (node (lf 126456052433063) (lf 963886874261880872) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695823) (lf 1004413777510744084) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 7748461248061741924360) (lf 141303419347177) (lf 141303419347177)) (node (lf 3506545) (lf 882806686598234160) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7453250302387237781643) (lf 1135026965952036954) (lf 8560199078488010473528) (lf 7453250302387237781643)) (node (lf 12416606357) (lf 864793391090106426) (lf 12416606357) (lf 12416606357)) (node (lf 135804116164807) (lf 1098983324385181746) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664395965) (lf 8707691942095406694412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14295408787) (lf 8043744265628499492880) (lf 8707854105766852788298) (lf 14295408787)) (node (lf 1423205656265465914) (lf 8855401042256591503444) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 794719) (lf 1098987168514957382) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 7231952420594004721684) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 963856090218020892) (lf 778263) (lf 778263)) (node (lf 15637995717) (lf 105012756086796) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 8117233999950018412552) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 846767994779959334) (lf 3457357) (lf 3457357))) (node (node (lf 10994520702000933650442) (lf 1135030259721961512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192783) (lf 860285396503117862) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 8117450172732132589576) (lf 16577880243) (lf 16577880243)) (node (lf 3375485) (lf 1062952873400696880) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490923020316) (lf 1098993765584617520) (lf 77978150488493595035746308)) (node (lf 129754989936780) (lf 927837188803641390) (lf 129754989936780) (lf 129754989936780)) (node (lf 133604958691475) (lf 860290894329774122) (lf 133604958691475) (lf 133604958691475)) (node (lf 2023543) (lf 9003056017858387312648) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 954842291477217296) (lf 8560172059089269456956) (lf 13892706443)) (node (lf 65424767508531) (lf 9298086860234290741312) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357895706) (lf 1004413780195098684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 9002956940865608237068) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 954848888546983964) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 1135024762164019286) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 127558314950736) (lf 942187) (lf 942187)) (node (lf 3260715) (lf 7748515297854340235284) (lf 3260715) (lf 3260715))) (node (node (lf 2214830097) (lf 864791188308672552) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 945832893937762316) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 8707628889501600137224) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 1044928579018031146) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764803079) (lf 107214598504502) (lf 8560172053591711318066) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 9298167915131978907694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 122608700391472) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 6789149493632830849036) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520417976457) (lf 9297942718657935556624) (lf 9003056046445689634876) (lf 88520417976457)) (node (lf 35737953558569) (lf 1008911877701107776) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869853) (lf 107764957970500) (lf 6241869853) (lf 6241869853)) (node (lf 8658067521) (lf 6936741465019331723284) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 7084387479601361141788) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151800) (lf 122604673695752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1098999263142862940) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 1098959680724140052) (lf 3506487) (lf 3506487))) (node (node (lf 319523) (lf 981890277923356712) (lf 319523) (lf 319523)) (node (lf 7315529797) (lf 105013292957716) (lf 7315529797) (lf 7315529797)) (node (lf 70926084186217) (lf 7305712368694143107080) (lf 70926084186217) (lf 70926084186217)) (node (lf 3211625) (lf 1062942977796210730) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9664798854) (lf 1008919579315667022) (lf 9002857885863061717048) (lf 9664798854)) (node (lf 11289920815357025861650) (lf 927841586850152502) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206597) (lf 860288695843356722) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658419804) (lf 945832893065068556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 864770301345923088) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 8265123242996786741326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 909835982755938374) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 1044916484390125588) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730829) (lf 8043708243428550230044) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504854511682) (lf 1004423672310235144) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 7453115184498247565320) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 801731998506172454) (lf 3178821) (lf 3178821))) (node (node (lf 31339370061863) (lf 1135023662652096552) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532717255) (lf 1004418175557320724) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 9002839845076273135624) (lf 140753663541484) (lf 140753663541484)) (node (lf 3228021) (lf 945857082320945200) (lf 3228021) (lf 3228021)))) (node (node (node (lf 86321394720907) (lf 131954482544752) (lf 990893079265935416) (lf 86321394720907)) (node (lf 2007219) (lf 8265096210403906191418) (lf 2007219) (lf 2007219)) (node (lf 1108007568553951382) (lf 1004410481391730744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513899808129212) (lf 7453367388276404027404) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 450583) (lf 9298122862643030704144) (lf 1062964968028782672) (lf 450583)) (node (lf 1548475) (lf 8855419056655101018196) (lf 1548475) (lf 1548475)) (node (lf 1843423) (lf 945866978798223434) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 7748461254658811691028) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 1008892086491807772) (lf 1319063) (lf 1319063)) (node (lf 15570878660) (lf 1004400582834143244) (lf 15570878660) (lf 15570878660)) (node (lf 16040943819) (lf 6567788562548890320904) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 8560172046994641551398) (lf 3490127) (lf 3490127))) (node (node (lf 11745452171) (lf 6863008546213539004462) (lf 11745452171) (lf 11745452171)) (node (lf 6510223377) (lf 860290894061338662) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 9002902895471056437256) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506557) (lf 990899676335603760) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204363) (lf 107212853674012) (lf 1062977062656868400) (lf 1204363)) (node (lf 61026184060971) (lf 8855392014166615818286) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605361344659) (lf 1004411579963850794) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 666609713886167052) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 1080943082922639376) (lf 8117477222917199183932) (lf 1187857)) (node (lf 101717107957927) (lf 954868682172563520) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1004423675799896124) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 9003056020057410568204) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 1080949679992406044) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 9298239996915272777818) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 134155384815696) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 9002893894868871446548) (lf 3457327) (lf 3457327))) (node (node (lf 532513) (lf 1080963973643681832) (lf 532513) (lf 532513)) (node (lf 8634058124478159274122) (lf 1044912086343999500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 846751500763267080) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 7231952432688632627242) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 1008913531397734458) (lf 990889780731052082) (lf 11208302727)) (node (lf 35737416622097) (lf 7084387493895012302902) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820693) (lf 6375997488) (lf 6241820693) (lf 6241820693)) (node (lf 16980598971) (lf 747674509326467084) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170764) (lf 7822257235954015617040) (lf 8707773037675025088580) (lf 87970662170764)) (node (lf 66524279136297) (lf 1135012667536113728) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321693) (lf 1004418178778546244) (lf 6510321693) (lf 6510321693)) (node (lf 8657969249) (lf 7748398204264028389396) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280084) (lf 837755300651417628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1004406080123928584) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1099005865245966440) (lf 16577798375) (lf 16577798375)) (node (lf 3178813) (lf 8560280123490093989908) (lf 3178813) (lf 3178813))) (node (node (lf 30239724216359) (lf 1135012667535654952) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315529741) (lf 860290892853379092) (lf 7315529741) (lf 7315529741)) (node (lf 62129454063665) (lf 8117369107938839773192) (lf 62129454063665) (lf 62129454063665)) (node (lf 3178861) (lf 846774590507466800) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033517067) (lf 116561319755860) (lf 8117450199120411656248) (lf 5033517067)) (node (lf 12550824083) (lf 1080963974181027894) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 882803389875388466) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139105067245805) (lf 8560090967907697573900) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7748434236364146507923) (lf 8043708236831480463376) (lf 1044943972181082182) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 8855446074954330406990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 945864779774967878) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293449) (lf 7231925398996240449556) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939724) (lf 7896161312436369653788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430101703) (lf 1098953083654496264) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044840) (lf 8707493781512778776584) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293509) (lf 7231952430489609371686) (lf 3293509) (lf 3293509))) (node (node (lf 57728185999399) (lf 117655797940264) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 1044957719029415956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 7748479262460251439112) (lf 7852679251) (lf 7852679251)) (node (lf 3252619) (lf 1098979471933243440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 85771571798154) (lf 6862891436130552741904) (lf 8117513249515194957880) (lf 85771571798154)) (node (lf 16443220153) (lf 8265105217603160948794) (lf 16443220153) (lf 16443220153)) (node (lf 712789) (lf 101161445752888) (lf 712789) (lf 712789)) (node (lf 1056879) (lf 8560172032700990390284) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 9298140877041540218896) (lf 1062977062656868432) (lf 14429642899)) (node (lf 16980091067) (lf 1080980466855444564) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 1044946171204460618) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 9002839851673342902292) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 1134992876326813724) (lf 1269911) (lf 1269911)) (node (lf 15570878600) (lf 860290892316508172) (lf 15570878600) (lf 15570878600)) (node (lf 9224444023324234301610) (lf 747672310303211528) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162451) (lf 909818389563260966) (lf 3162451) (lf 3162451))) (node (node (lf 15771984011) (lf 9297996778346138517550) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 91265841102886) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 9002920909869565952008) (lf 68727329300565) (lf 68727329300565)) (node (lf 3441023) (lf 1098987168514752560) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 878307490117713936) (lf 1098989367538040880) (lf 155653)) (node (lf 1941675) (lf 8855301942174068244526) (lf 1941675) (lf 1941675)) (node (lf 102158438002440724053245970) (lf 1062954526560845862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 1098953083654373384) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301739535) (lf 702640714760290320) (lf 9003002001051137835064) (lf 5301739535)) (node (lf 2007229) (lf 1135009369001230394) (lf 2007229) (lf 2007229)) (node (lf 794709) (lf 1062950674377728056) (lf 794709) (lf 794709)) (node (lf 974943) (lf 8560199054298754662412) (lf 974943) (lf 974943))) (node (node (lf 3825377289) (lf 9298239956233342550032) (lf 9003074085033454960744) (lf 3825377289)) (node (lf 12953559197) (lf 981902374564741206) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564941984) (lf 1098989367538212938) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211559) (lf 7748479269057321205780) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 954858784151683112) (lf 1564823) (lf 1564823)) (node (lf 7181393995) (lf 891789698409218060) (lf 7181393995) (lf 7181393995)) (node (lf 8389533805) (lf 6789167505832317108232) (lf 8389533805) (lf 8389533805)) (node (lf 3178841) (lf 8560280133385698639910) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409359877) (lf 878307492130979886) (lf 8117396152626348228658) (lf 1409359877)) (node (lf 91277957943849737030778894) (lf 963865985822670894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 1098983323848310826) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131113) (lf 7453151215494289850380) (lf 8121131113) (lf 8121131113))) (node (node (lf 82208726765350394861289480) (lf 7600842263873569800208) (lf 1062952873400860732) (lf 82208726765350394861289480)) (node (lf 135801968320663) (lf 963875881427320896) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 1099000917242314812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 7231871355800711905300) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 8264925057125391384604) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 1135039055815180400) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1062964968028889170) (lf 7315726437) (lf 7315726437)) (node (lf 3195187) (lf 8560199058696801173524) (lf 3195187) (lf 3195187))) (node (node (lf 10805813393) (lf 1008908577555300392) (lf 10805813393) (lf 10805813393)) (node (lf 6241738821) (lf 1098983321835044876) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 990866690986606600) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 8707746001783609655338) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 981891934036115520) (lf 7231970454783723536440) (lf 13355901063)) (node (lf 62125695639569) (lf 8043645207327418089526) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045589) (lf 120952655151152) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 765688907835981836) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 9297996761853464100880) (lf 1062957271447371844) (lf 5570207763)) (node (lf 8120639529) (lf 954876378753957966) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 1044957722250641476) (lf 8389369885) (lf 8389369885)) (node (lf 17249050817) (lf 828743699055116308) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 8043645193033766928412) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 909801897895477256) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 5460866824533992112136) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 7231889380094826070054) (lf 3375425) (lf 3375425))) (node (node (lf 127005338427527) (lf 1080977167783411752) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249124504285802479684) (lf 891794096455729172) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 111225898279995991730552880) (lf 7231952413996934955016) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3408241) (lf 1062947375842476080) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13624270987) (lf 1135024766928781398) (lf 8117459206319666413624) (lf 13624270987)) (node (lf 1089973376620322962) (lf 8043645209526441345082) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 1004423675128807474) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 828739302619283468) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981046450943836164) (lf 7896161305839299887120) (lf 1062960569982255178) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 1135020364117508174) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 1044957722384859206) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490065) (lf 8707664924895688933396) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 8043744272225569259548) (lf 778273) (lf 778273)) (node (lf 15503777927) (lf 860278797688422412) (lf 15503777927) (lf 15503777927)) (node (lf 7315742795) (lf 7231790284410349322248) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 8707691956389057855526) (lf 3260743) (lf 3260743))) (node (node (lf 57728185999369) (lf 1135026961187029032) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223439) (lf 860280998456541222) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 7453367386077380771848) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 945859281344233520) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155655) (lf 1080971122617221136) (lf 129749620490288) (lf 155655)) (node (lf 1941693) (lf 8043708253324154880046) (lf 1941693) (lf 1941693)) (node (lf 118211795902611) (lf 105014769352746) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662549) (lf 8707854069482969071624) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745239183) (lf 837748699420753936) (lf 7453367414664683094076) (lf 11745239183)) (node (lf 1499191) (lf 8265069192104676802624) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 882808887433527356) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 1044912086343876620) (lf 2105591) (lf 2105591))) (node (node (lf 466953) (lf 837755296490520604) (lf 466953) (lf 466953)) (node (lf 2072765) (lf 9298167937122211463254) (lf 2072765) (lf 2072765)) (node (lf 942181) (lf 120952655151184) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 9002857866071852417044) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 95665565057064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 1004413776973873164) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484331) (lf 7748398197666958622728) (lf 16980484331) (lf 16980484331)) (node (lf 3359067) (lf 828755793683021866) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 954870335600754742) (lf 8117414167024857743410) (lf 4630683653)) (node (lf 1071961176664260774) (lf 9298140893534214635566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433491) (lf 105015977410608) (lf 7852433491) (lf 7852433491)) (node (lf 113643749955258445950943288) (lf 8707529812508821061644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907429036952849072136) (lf 8264925050528321617936) (lf 8707854098070271393852) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 981890279936835648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 909834889686761540) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 9002758786880050085908) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 7084369465202851627036) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288176160) (lf 666607518017028104) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 1044957723861254236) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 990873288056635412) (lf 3359031) (lf 3359031))) (node (node (lf 15100813457) (lf 927847081589604392) (lf 15100813457) (lf 15100813457)) (node (lf 6241738765) (lf 1004393986301149204) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 6789203534629336137736) (lf 16040714415) (lf 16040714415)) (node (lf 3260771) (lf 945849385739747370) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2751602697) (lf 105561169879104) (lf 8117414170323392626744) (lf 2751602697)) (node (lf 1466419) (lf 9298023804341949300790) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 129757338239024) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329366077) (lf 882782497342357516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013707411) (lf 8043645186436697161744) (lf 9002956971651933814852) (lf 12013707411)) (node (lf 33539064487979) (lf 8855401038958056620110) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 1098986074036666436) (lf 123709890977949) (lf 123709890977949)) (node (lf 1157563658807279808) (lf 909808493555744788) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 121506840682637) (lf 9298023790048298139676) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 945830694914506760) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 6936606350433440595976) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 91264834207782) (lf 3506497) (lf 3506497))) (node (node (lf 126455515504774) (lf 1008922871206674472) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535523139655) (lf 81370236452884) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837160) (lf 8117396129536604045320) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3539313) (lf 891813885987192880) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1155085) (lf 123153356161091) (lf 8707773031077955321912) (lf 1155085)) (node (lf 16443187379) (lf 9298023806540972556346) (lf 16443187379) (lf 16443187379)) (node (lf 135804116066455) (lf 860290895269298232) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131228) (lf 9002839847275296391180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14295474325) (lf 8265105194513416765456) (lf 9003056054142271029322) (lf 14295474325)) (node (lf 1423205656064114716) (lf 963886876543598676) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 7305739396888977145876) (lf 3326229) (lf 3326229))) (node (node (lf 778255) (lf 8265123215508996046876) (lf 778255) (lf 778255)) (node (lf 13356277897) (lf 122604942131212) (lf 13356277897) (lf 13356277897)) (node (lf 16846266603) (lf 8707529810309797806088) (lf 16846266603) (lf 16846266603)) (node (lf 3359055) (lf 8117414160427787976742) (lf 3359055) (lf 3359055))) (node (node (lf 10994736874783047434250) (lf 131949449314344) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 1004400584578973734) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 8707745983091911983112) (lf 16846315731) (lf 16846315731)) (node (lf 3391869) (lf 1098981670956531760) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 963877533110681628) (lf 1044956066809086000) (lf 1138823)) (node (lf 1433647) (lf 9298086850338686091310) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 882810541734133802) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 9003074032256896827400) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 963849490866176016) (lf 8707746011679214305340) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 7896161332227578953792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 105015977574460) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 8560280119092047478796) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 963856087935942684) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 8855446081551400173658) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 129749620613200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 8117450179329202356244) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 927841584031383592) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 1004418175020449804) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 9002776794681489833992) (lf 7584211051) (lf 7584211051)) (node (lf 3490139) (lf 1098971775351783466) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4765048839) (lf 1135014320695902262) (lf 9002893911361545863218) (lf 4765048839)) (node (lf 35737416622121) (lf 1080959576134516782) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158293) (lf 122608834625584) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 6936723446222775697420) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 7084369458605781860368) (lf 909834882237677636) (lf 720655664502898824)) (node (lf 4362543159) (lf 9298167925027583557696) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 107758515519556) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 7231889370199221420052) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 7822257242551085383708) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445602264933595545760) (lf 1004400582565707784) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274535) (lf 1099000919389798492) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 8117513229723985657876) (lf 3359035) (lf 3359035))) (node (node (lf 352291) (lf 1008911876090232872) (lf 352291) (lf 352291)) (node (lf 5436383245) (lf 1004400583371014164) (lf 5436383245) (lf 5436383245)) (node (lf 62129722695761) (lf 7453286321284087955464) (lf 62129722695761) (lf 62129722695761)) (node (lf 3228009) (lf 1098971775352045610) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1138699) (lf 113262784872526) (lf 7453367412465659838520) (lf 1138699)) (node (lf 12550856883) (lf 9298086854736732602422) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1004403883919212594) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658419772) (lf 990868890009862156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013756563) (lf 9298023783451228373008) (lf 9003056050843736145988) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 8855419053356566134862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218709) (lf 1004413780866187334) (lf 139103322218709) (lf 139103322218709)) (node (lf 3285391) (lf 1062930883168043028) (lf 3285391) (lf 3285391))) (node (node (lf 6936696433977169445004) (lf 8265069172313467502620) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 1044909887320743944) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 630578719991365640) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 8707664934791293583398) (lf 3195205) (lf 3195205))) (node (node (lf 26940786663433) (lf 981902372551442472) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813078204559) (lf 990873288258060308) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 7231970428395444469768) (lf 140753663541480) (lf 140753663541480)) (node (lf 3277173) (lf 990893079265738800) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9731940491) (lf 138551552344184) (lf 1044936275599687736) (lf 9731940491)) (node (lf 16443138197) (lf 8855392020763685584954) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553853078) (lf 1004411580903374904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9335178535360133824700) (lf 882782498147827724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 712727) (lf 8265123208911926280208) (lf 1044956066809086032) (lf 712727)) (node (lf 12685107357) (lf 8855446078252865290324) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 1004418179181199434) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 8117396136133673811988) (lf 3473693) (lf 3473693))) (node (node (lf 1319055) (lf 9298167905236374257692) (lf 1319055) (lf 1319055)) (node (lf 13289160840) (lf 860288693293219852) (lf 13289160840) (lf 13289160840)) (node (lf 16846250187) (lf 6789149491433807593480) (lf 16846250187) (lf 16846250187)) (node (lf 3178833) (lf 8707745999584586399782) (lf 3178833) (lf 3178833))) (node (node (lf 15772016811) (lf 7084387489496965791790) (lf 15772016811) (lf 15772016811)) (node (lf 7583965201) (lf 882796792805621798) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 7748542312855034740744) (lf 2007157) (lf 2007157)) (node (lf 3539325) (lf 1062957271447273520) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597579) (lf 1135014318951071772) (lf 1099005860212703280) (lf 1597579)) (node (lf 61026184060967) (lf 954858786567913518) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929206034056162730178) (lf 122606955659306) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 6567707499954620760076) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175837705) (lf 79172890591248) (lf 8560199080687033729084) (lf 26939175837705)) (node (lf 101717107957911) (lf 9298113881832055013440) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1062954528037240892) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 9003074034455920082956) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 85769960357916) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 1135026961187274842) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 990907373118521426) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 8707754996888236507156) (lf 3506479) (lf 3506479))) (node (node (lf 794657) (lf 100063611633704) (lf 794657) (lf 794657)) (node (lf 5436432453) (lf 1044957718492545036) (lf 5436432453) (lf 5436432453)) (node (lf 16175194347) (lf 882780298319101960) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 828755795293700138) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355786375) (lf 107214866939962) (lf 1044932977064804402) (lf 13355786375)) (node (lf 62126769446959) (lf 8855274924974350483510) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433477) (lf 14965932080) (lf 7852433477) (lf 7852433477)) (node (lf 16846315739) (lf 8560036924712169029644) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662170760) (lf 7896044212248988041232) (lf 9002920942854914785348) (lf 87970662170760)) (node (lf 8120639543) (lf 7896161339924160348238) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 990899676537126980) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969217) (lf 8117333085738890510356) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280076) (lf 9297996768450533867548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 882810539452432392) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1099005860212703327) (lf 15638257863) (lf 15638257863)) (node (lf 3277117) (lf 8707854076080038838292) (lf 3277117) (lf 3277117))) (node (node (lf 88859811084653856798556166) (lf 954876376337989672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628101) (lf 1004406080929234964) (lf 7315628101) (lf 7315628101)) (node (lf 111225898279995991999184976) (lf 8560090965708674318344) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3244397) (lf 909824986230177840) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9597722763) (lf 981902379597906006) (lf 8560172056890246201400) (lf 9597722763)) (node (lf 16308986035) (lf 9298239977124063477814) (lf 16308986035) (lf 16308986035)) (node (lf 990909030104334484) (lf 1004410480989077554) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139105067245789) (lf 9002812825677532119052) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1220629) (lf 8265069165716397735952) (lf 8707854103567829532742) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1008919574282502222) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520916) (lf 1004418178912763974) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3195149) (lf 7453286327881157722132) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 8265096193911231774748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 1099000913752653832) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860028456) (lf 9002641686692668473352) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342661) (lf 7453313359374526644262) (lf 3342661) (lf 3342661))) (node (node (lf 57727112241161) (lf 1135024762163740712) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 1062930883168428052) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 8117414143935113560072) (lf 7852679219) (lf 7852679219)) (node (lf 3375481) (lf 882808885621522480) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1171471) (lf 7084252365015470014480) (lf 8707809059874974351416) (lf 1171471)) (node (lf 1515669) (lf 9298140900131284402234) (lf 1515669) (lf 1515669)) (node (lf 8120967255) (lf 945860937456959544) (lf 8120967255) (lf 8120967255)) (node (lf 1056863) (lf 8707745985290935238668) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 8855446040869469945872) (lf 1099005860212703312) (lf 12282159239)) (node (lf 139100906021021) (lf 9298239993616737894484) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321745) (lf 1044957722653294666) (lf 6510321745) (lf 6510321745)) (node (lf 3440927) (lf 7231970434992514236436) (lf 3440927) (lf 3440927))) (node (node (lf 1269903) (lf 819750793317302312) (lf 1269903) (lf 1269903)) (node (lf 15570862216) (lf 1004406080392364044) (lf 15570862216) (lf 15570862216)) (node (lf 1941613) (lf 8117315064743311228936) (lf 1941613) (lf 1941613)) (node (lf 3195219) (lf 8707773021182350671910) (lf 3195219) (lf 3195219))) (node (node (lf 129205167055019) (lf 7600923345159537033262) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 122606687223846) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 945830694042075144) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3473791) (lf 111056043720752) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 954870333050617872) (lf 115454224498736) (lf 286725)) (node (lf 12684976269) (lf 864786794020339758) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020455122562727954) (lf 1062972118746890278) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 8707809033486695284744) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301985295) (lf 9297861653864642740240) (lf 8707908139066776682552) (lf 5301985295)) (node (lf 16443220117) (lf 7822347334334842257472) (lf 16443220117) (lf 16443220117)) (node (lf 991317) (lf 1098983324787834936) (lf 991317) (lf 991317)) (node (lf 909407) (lf 8707773006888699510796) (lf 909407) (lf 909407))) (node (node (lf 172041) (lf 1134986279257047056) (lf 172041) (lf 172041)) (node (lf 16980123837) (lf 9298140915524447191126) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564941984) (lf 1099000918181838922) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227943) (lf 8117414150532183326740) (lf 3227943) (lf 3227943))) (node (node (lf 1826967) (lf 963865983540641832) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 1004411577950584844) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389501029) (lf 6936741458422261956616) (lf 8389501029) (lf 8389501029)) (node (lf 3211609) (lf 8707908129171172032550) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630585349) (lf 1008913530592428078) (lf 9002839868166017318962) (lf 4630585349)) (node (lf 96218744414351) (lf 9298122879135705120814) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 105015306240048) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 666609716033650700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907356971112272592904) (lf 7822203192758487072784) (lf 1098981670956695612) (lf 82209907356971112272592904)) (node (lf 7010591510958326464662) (lf 9298122889031309770816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 891820491177246788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 747678907372978196) (lf 1827007) (lf 1827007))) (node (node (lf 14698111115) (lf 8855220867485170778140) (lf 14698111115) (lf 14698111115)) (node (lf 35738222010417) (lf 105014501302310) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 1062972121699680338) (lf 7852597349) (lf 7852597349)) (node (lf 3227955) (lf 8707773011286746021908) (lf 3227955) (lf 3227955))) (node (node (lf 12953329821) (lf 1080966172666970152) (lf 12953329821) (lf 12953329821)) (node (lf 7315480645) (lf 1098955282677751820) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 1044909887320358920) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 9002893906963499352106) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 1008913531800387648) (lf 7305757431078695960632) (lf 13356032135)) (node (lf 62126769446929) (lf 8265006136212335362102) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 122610311200816) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 8707628891700623392780) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 7600923328666862616592) (lf 1098986069003206724) (lf 5570453523)) (node (lf 12953526455) (lf 9298113889528636407886) (lf 12953526455) (lf 12953526455)) (node (lf 105181121531399715726983196) (lf 1062957277017636932) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17248952545) (lf 846758097833033748) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572230797) (lf 8265006121918684200988) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 1004413776705437704) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 6272523563778688778248) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 828753594659766310) (lf 3408193) (lf 3408193))) (node (node (lf 127005875298439) (lf 113257751363624) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249052440094292082700) (lf 1004411578487455764) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 111225898279994892218925104) (lf 7453313342881852227592) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457393) (lf 1098976173398310960) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13624369291) (lf 1008926176385433690) (lf 909828285167910968) (lf 13624369291)) (node (lf 12685090995) (lf 8265006138411358617658) (lf 12685090995) (lf 12685090995)) (node (lf 5839151175) (lf 1062954527366152242) (lf 5839151175) (lf 5839151175)) (node (lf 139104664527069) (lf 8117396131735627300876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537312403) (lf 8855391997673941401616) (lf 8560235117180634153034) (lf 10537312403)) (node (lf 68723570860061) (lf 8043744303011894837332) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 1062958370959122502) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3522833) (lf 9002812830075578630164) (lf 3522833) (lf 3522833))) (node (node (lf 221199) (lf 8265105201110486532124) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1004393985764278284) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 666607517010395144) (lf 7315742763) (lf 7315742763)) (node (lf 3342667) (lf 9002839861568947552294) (lf 3342667) (lf 3342667))) (node (node (lf 10920724719606218145800) (lf 1080987063388209192) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965263) (lf 105014500917286) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 882780299124572168) (lf 16443662515) (lf 16443662515)) (node (lf 3187075) (lf 990895278289027120) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 107212048367632) (lf 134148203872304) (lf 155659)) (node (lf 1941645) (lf 8265069182209072152622) (lf 1941645) (lf 1941645)) (node (lf 133605361361107) (lf 860285396771553322) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549845) (lf 9003001974662858768392) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892722831) (lf 864770297587630096) (lf 882808886426894396) (lf 13892722831)) (node (lf 31339772796967) (lf 8855365002464456196160) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 1004410481660166204) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 1062926485121794060) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450144256008) (lf 864776894657396764) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 16980091037) (lf 1080981566367072342) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 122610311200848) (lf 876647) (lf 876647)) (node (lf 3195179) (lf 7453367392674450538516) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 1135002771930857512) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 76972189941772) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980517101) (lf 8117333079141820743688) (lf 16980517101) (lf 16980517101)) (node (lf 3391835) (lf 93463857463338) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 1008913531129298998) (lf 9002857882564526833714) (lf 1105927)) (node (lf 1071961176664260750) (lf 8855446057362144362542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933397) (lf 107764957872176) (lf 5704933397) (lf 5704933397)) (node (lf 8389615707) (lf 9002677717688710758412) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907429036952849055752) (lf 8855220860888101011472) (lf 9003002003250161090620) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 9298140903429819285568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 909834883244310596) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 765693303735009300) (lf 8658067569) (lf 8658067569))) (node (node (lf 18143888187405) (lf 8855256896282189807644) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268019740704) (lf 1004393985495842824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 1062970465587028060) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 1044916484390387732) (lf 3424567) (lf 3424567))) (node (node (lf 15101075617) (lf 954868679756480552) (lf 15101075617) (lf 15101075617)) (node (lf 7315480589) (lf 860280997248581652) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 6936777487219280986120) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342691) (lf 990885382684540970) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740061023700435124228) (lf 107215269593152) (lf 8560136028093227171896) (lf 9740061023700435124228)) (node (lf 11289920815357227327522) (lf 8043708257722201391158) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704470319301) (lf 134153237332016) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329235005) (lf 909804095509233676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161191059) (lf 8265006115321614434320) (lf 8707854102468317904964) (lf 14161191059)) (node (lf 32439015923739) (lf 963883578008715342) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766869) (lf 1098986069003329604) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 81369229557780) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 7822347314543632957468) (lf 103914386137229) (lf 103914386137229)) (node (lf 14228693186) (lf 1004418174752014344) (lf 14228693186) (lf 14228693186)) (node (lf 66528037642343) (lf 7231754255613330292744) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522881) (lf 1044926379994775590) (lf 3522881) (lf 3522881))) (node (node (lf 126456052375686) (lf 1080980466318344232) (lf 126456052375686) (lf 126456052375686)) (node (lf 100949364644900102929465358) (lf 122605479264276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837160) (lf 8560117987306438590472) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3178869) (lf 909828284765110320) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1946296333) (lf 123158389522528) (lf 9002920936257845018680) (lf 1946296333)) (node (lf 1548467) (lf 8265069188806141919290) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951430) (lf 882810542673657912) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345131196) (lf 846753701128798220) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 116558702747794) (lf 8855401004873196158992) (lf 990907372917112912) (lf 116558702747794)) (node (lf 1423205656265465884) (lf 9298122900026426048596) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 778327) (lf 111057050402890) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 7453313349478921994260) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 981870488727535644) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637995657) (lf 860285394758287372) (lf 15637995657) (lf 15637995657)) (node (lf 15906726091) (lf 9002677715489687502856) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 7453367402570055188518) (lf 3408207) (lf 3408207))) (node (node (lf 10994736881380117200906) (lf 1135039055815114792) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 860288695038050342) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 9002893888271801679880) (lf 16846315699) (lf 16846315699)) (node (lf 3416479) (lf 909834881834975280) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 981891931620196380) (lf 1062970465587003440) (lf 1204359)) (node (lf 26941189349415) (lf 7896161322331974303790) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953375891) (lf 882798991828877354) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 6124985642184786214924) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 981863889644093456) (lf 8117459208518689669180) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 8265096213702441074752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 103360469008444) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 8707854071681992327180) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 981870486713860124) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1008926171352268890) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 129757338239056) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 8560172037099036901396) (lf 3326251) (lf 3326251))) (node (node (lf 6509830173) (lf 954863182198259752) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 990868890211549196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 801715503818473480) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 9002812842170206535722) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597689991) (lf 878307492936286266) (lf 891810588123512882) (lf 9597689991)) (node (lf 26941189333009) (lf 9298239972726016966702) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820741) (lf 122609103093808) (lf 6241820741) (lf 6241820741)) (node (lf 16980599019) (lf 7231871351402665394188) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 819734305072136208) (lf 8117477227315245695044) (lf 720655664502898824)) (node (lf 66524816023607) (lf 1080969471739166784) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321749) (lf 122608700489796) (lf 6510321749) (lf 6510321749)) (node (lf 8658034785) (lf 7453250299084138692628) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569869) (lf 8264979100320919928860) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 860288693024784392) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 1062977062656868447) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8707809040083765051412) (lf 3506491) (lf 3506491))) (node (node (lf 417827) (lf 1080969471201902632) (lf 417827) (lf 417827)) (node (lf 7315628113) (lf 860288693830090772) (lf 7315628113) (lf 7315628113)) (node (lf 62129722695729) (lf 801715505831755784) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260777) (lf 8707908131370195288106) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2885787659) (lf 963886881576763476) (lf 882806687403638840) (lf 2885787659)) (node (lf 12282388627) (lf 8265123229802647207990) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 860290894866645042) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658288700) (lf 1044912086343614476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 7822347307946563190800) (lf 9003074065242245660740) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 981897976518230094) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890928797) (lf 108858027147334) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326211) (lf 1098959680723877908) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 927827293198991388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 1044957718224109576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 7748263089678137262088) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 9002812839971183280166) (lf 3227973) (lf 3227973))) (node (node (lf 57727649128487) (lf 1008923970718318632) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717199) (lf 1004423673115541524) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663525096) (lf 7305757404690416893960) (lf 140753663525096) (lf 140753663525096)) (node (lf 3309941) (lf 1044936275599491120) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10537246859) (lf 702640709391581200) (lf 1062950674377605176) (lf 10537246859)) (node (lf 1548473) (lf 954865383637680186) (lf 1548473) (lf 1548473)) (node (lf 9076798001593970114710) (lf 1004413779926663224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872510601273245884) (lf 7748515293456293724172) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 5838921751) (lf 8855419019271705673744) (lf 1062970465587003472) (lf 5838921751)) (node (lf 16980091067) (lf 1008922872817385556) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 990902975072010314) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 8560117993903508357140) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 1080949680529866780) (lf 1564833) (lf 1564833)) (node (lf 127556637982856) (lf 828739303625916428) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250155) (lf 6936723444023752441864) (lf 16846250155) (lf 16846250155)) (node (lf 3211601) (lf 9002893904764476096550) (lf 3211601) (lf 3211601))) (node (node (lf 12550758539) (lf 8264979110216524578862) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 1004410480183771174) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329415253) (lf 8560199052099731406856) (lf 68727329415253) (lf 68727329415253)) (node (lf 3359103) (lf 1098986069003108400) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597587) (lf 107215269134376) (lf 1099008059235991600) (lf 1597587)) (node (lf 25841409253391) (lf 9298113871936450363438) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 1004423674591936554) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 1134986279256391696) (lf 8707773033276978577468) (lf 44531361882121)) (node (lf 135802102669491) (lf 8043744292016778559552) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1062952873400983612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 747678905225494548) (lf 2023647) (lf 2023647))) (node (node (lf 14698127515) (lf 1134992876326158364) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 1080987063925211232) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1004423677276291154) (lf 1925315) (lf 1925315)) (node (lf 3211569) (lf 909808493958610964) (lf 3211569) (lf 3211569))) (node (node (lf 4362346513) (lf 1135007169977434152) (lf 4362346513) (lf 4362346513)) (node (lf 6241787979) (lf 1062954524816015372) (lf 6241787979) (lf 6241787979)) (node (lf 16175194343) (lf 891787497708060680) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 7453367404769078444074) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 927848738507571264) (lf 1098976173398556722) (lf 11208351879)) (node (lf 62125695688721) (lf 837769594302578742) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704818709) (lf 115461539381296) (lf 5704818709) (lf 5704818709)) (node (lf 16846315707) (lf 8707610877302113878028) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662154376) (lf 8264979093723850162192) (lf 945863679390908484) (lf 87970662154376)) (node (lf 4362543145) (lf 8043735292514105196622) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 1004423676336767044) (lf 8389369941) (lf 8389369941)) (node (lf 8657838145) (lf 8707628896098669903892) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663780156267462668) (lf 7600923335263932383260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 882780300131205128) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1099008064269221996) (lf 15638257831) (lf 15638257831)) (node (lf 3309885) (lf 8707908119275567382548) (lf 3309885) (lf 3309885))) (node (node (lf 88859811120682653817520134) (lf 963883575726948392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241689613) (lf 882810540257738772) (lf 6241689613) (lf 6241689613)) (node (lf 111225898279995991999184944) (lf 8707664918298619166728) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3260781) (lf 97861903990832) (lf 3260781) (lf 3260781)))) (node (node (node (lf 10403029131) (lf 1008923977362178134) (lf 8707746009480191049784) (lf 10403029131)) (node (lf 16308920467) (lf 1135007169977974838) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 891810589130145842) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067180253) (lf 6936804511016068513804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46731190509587) (lf 8855364976076177129488) (lf 945866977925791818) (lf 46731190509587)) (node (lf 9224227823600260169882) (lf 9298167932724164952142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927827197329564) (lf 990900776048754758) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375377) (lf 801722102901522452) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615890572) (lf 8855392004271011168284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 860268902083624972) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 666607514862911496) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 828753596270444582) (lf 3162439) (lf 3162439))) (node (node (lf 31339370061833) (lf 1008926169741606952) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071978770998050958) (lf 1062972117538930708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 8560136001704948105224) (lf 7718199347) (lf 7718199347)) (node (lf 3408249) (lf 891816085010481200) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1140973579) (lf 7822122127965194256400) (lf 9002956965054864048184) (lf 1140973579)) (node (lf 2007225) (lf 1008908579166224442) (lf 2007225) (lf 2007225)) (node (lf 794711) (lf 1004418177973239864) (lf 794711) (lf 794711)) (node (lf 1007727) (lf 9002893890470824935436) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 1008885489422041104) (lf 1099008059235991632) (lf 14429642887)) (node (lf 1581245) (lf 1135023662652391508) (lf 1581245) (lf 1581245)) (node (lf 106390194929471084095471648) (lf 1062960575552520266) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3473695) (lf 7305757411287486660628) (lf 3473695) (lf 3473695))) (node (node (lf 1564827) (lf 837765192095219752) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 8560036922513145774088) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277139) (lf 1044926379995037734) (lf 3277139) (lf 3277139))) (node (node (lf 1053944579064422538) (lf 7822284274044454305838) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033618214931) (lf 1004418176765280294) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 990866690986868744) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3506559) (lf 990902974870536240) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p33763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c377422f8392073c2a1822ea4a744740e7853f06f149461158095011a014a927c02d0699493607287a306991cbe3f1872ea49744f412852499fb219347ed52478b46173a922c04d1b31490e08e8154a48301346cd523f8c0648f61a6875b0fad48ee0d38336a4731bac3eb5237807e48c40e652358076011c1bc5233808e15241b45231812a0244010434d86760d32282c4d50a0948be7688fe702623952406c125101948b690f85cca45710b4220843d1e2548a631c84d30ce110861a48420a44f110421e8ea4a44b0c8c04691488df31d4437c5223822e18cc1fe8490a44318ec16c521f8b3e167429147e18fc61f8290ec2c505860af44c95219858a0b0c40f4d45a432487409a81371a8948766b581311ab1486e29f8560a433358c6a681331bb9458e29185612326458a90bcf1b085e433290ac68d0d2a19b2909c9b9123a0b8c4d444218be21082908c34906861182907c11b00ee0552906c6c10b1e19ba905c4f70c3a0d8423a52099fee3b5c219901288430364210482190420afc427483d909e0b8c41e5207868e15e4291520593d2013447f40198a3600640e742db863e0b6a901c03b00a548062b380570a2a07b43d787178e861c5a525ca4b057e0ad44ce4a4b93720ae452551ff819e108a8fec01900a547ee8f891f4a3f303bc8fbc01700a547d601d81cea3e713d427b841ca3e3151c2a186a8a3df07c416c4251836e094253bc23f140d25864b08a7705c62a6a8f6c63b05b5458e3609162a3d71b1419a51e9869210828f3c58d0a4547963dc86db8f361b6a888c6a10d3e44427fdcffb200a0f34807475f8a7e072a38cc75f0e31478e041822285bb0c7c16e51e1863e18ec16e51df834a01e405d4231864608c28eec31d034e0cc28edc5290ab107ae0da805703d5476611691d78b56169c2914e83836a015c0f745098d8e142219cc6cb067139e674191d71cf20e9c74b51d79d06475c1d28e7ca3af0eac741ce871d060ef473951d5a3aa366404f8e48a3ab02840518d4aa3a73b148e8c1071b31473e18f85e30bce0b7a867c3ad0752433a02dc1b500b607ba3adc79b0eb51bae3cd86eaa2cb0b1430147a38eba1bb63a186ec8de71afc1718195022e0c5c3ce879f0f461fe43f787a50e6a1bcc3a691650276441c12680dd05620a2a88ec54922390f7e279808f07bd473618e86cb035e0cd28e5c6cb239306bc19b51c78b320c6c11f8083044147163f687ef0f89470e04680baa3830c248dfc6c5066d46f6359832aa37713ac35d83f709fd46e60d583368cef01e403b8677007e00828dbce4d04163f728dac34509f213dc1b4518f835a463a8d6c6cb235946ce02d81eca36307cc0fa83988e47177422080c30c0a44f412940bf8fce1c8a05cc0bf02ea02e28d7c2390486228a8d6c4f3035e14228d5c0d908490a5e18c82968db31b643aa5167862a459a8d4c345008202641b451a7853644728d2c021223e098415551a380c60e528d0c11f02360e528cfc745233b1fe438c519b89d613fc09c91998f3e465e3f786f2a32b1d7c3b651938c6e18d429151918356463e04680bca31b018c1cb518ba01a0e9c7fe5181a31643148c090b4a317462c1d483a71d1d462e87283c11d0146262ba83930c7a148a8c3c31d067146160b380aaa30704542495181875e0e9c73a517f8b3208e42e2513b89f2026489d517d80c60e628bdc63d081e128a8bcc4d322ef0c4433a5175a2ea43141df8e8ea2eb0ef41e18e74a2e73e041e08e3aa2e33a2c87b83c1218145be27581a322ce13fc8b6c74d22d71e943d15169835602f28b3c1a3065d4596319811705a5458e2ce86a882bf13cc26b850482bb05740b8815ea2c3111c06180e4a2bf14dc01a8358a2bb048401046d98fd21b628adc5a30ba545660d686cb2289455e1fd845a8eaf1d5c3dec7db0f79455632686048dab1b543ea8604a2a7188408082aaa2a3172c2e486a8a29f10d406280e4a29b18840808472a29716842e951498b4608c28a3c639094515de0bc817308e61aa420585770a4545162798508a2830d1c8a051438542175e02181ce8ba3174434785d6a28315e403483969e1b4504786827f1dd1450614282771df544fe32182d88193032c064818ca27b1c8c3f387cea27716b41ef5139864616b41185137864608ba885c4f90b5a0f8a33bc143029201dc0c680c9221519d633a868b0ced442e03d802102860524885513589f20f7a3afc7f90f851b46368875ea267001c000853503791dae3e4876aa2570d0c895470d8fce1c32898c0070006159c0f6512f87563fca896c5670aca3e7a3bfc6d50efd1ece2ac86d38da61eca3b0c6d30ec11c163f48704a25711641a7422b864608aa894c7050fd21c3a381c7e70e051c4639387db0e21449e29a8558a24b02bc891c7a10dc71f24371512181f603fc010511f81fa03e40104337863a0cda88ec047039d0cb618a832ca23716ec2dc9086a23305cc0bd815aa22f445c82d83a920d1445e1d683bf20a9445608d811f0731444e889906d07824152889c3af0752417a888c14502960632414c17502fa056a406c6930d1607dc16e480190022124402823f10492006400882904762032887d10f0b7216d47f4510f9fd616ec858510da09e16d48284801847a091c400510b80860632884c23d048e22c279ac42b086e3cd2883c1a30655) (ReplayFast.packedGroup 6 0x1bdc3a6530f810a02aa986c58523b14c2e0ba9144a6131b042c7915aa59b4b440f8833702e205d496653078d2e4aa2982c6c9237149b6361926ca60707c48f042d582260b52980c1190236008216ac2e705a946fe0d591bea5ff047c0ad46fd8dc61bf297ec78f0edd4bee08c80e902b14be634686950ce54bde361863b0ce54bd672a8e4d074a393a979c6190d514bc61c092ef8b360f3a976c63f05b617ae2f586a8a5d7069c974c6c9066d4b9e2cd8220a5cb1a3c11852cf823a4b3a971d2e3077e0eb47f752e39fe60ea47ff52e18c860b7296fc639099619ca8ecc0830b32476296ec1f1255205f48f052db85d21acc19652b383264b5417392b2a5b3020c11d80aaa5af0704156869d04654b5625e92d38d6213fa968c1f10d161a3c16e817d255145fe3d087c70dc61e748ce8245010616648bf87f903ba02b2967c1f1259b4aa434b82dca597044c16ac63105a94b263638506a58f1acc96152c58d921752961c32d2583196495fc7d50e8d4a0e35e9282a57b059c95752bb8c660e0424952b9a23e0ab295bc645094d4ad603a8020a567044c25e81970f3e465c037813ca4ef165c93b52b18476020c957c32d24fe02aa131c63f04c54ab604580bc84c7048413182dea5570234954c1f1226d4a0e94187cd0b854a2e2c286af098a045431783810cb24a2c24952a78cb24a9637c87f4a547045c24952a1811a477a94fc35d0a454a7601d81cca5370dbc05e5223a44613fa8c2d18502794a6629f81cca52f06a48a25295823e1292949c597079d4a460be80b6a51f045425a928d8c5e124a945c7430fe54a261ad83dca50f038409d467b86b60f842e3c69d08e917062e3867b0b814a160cb84fea5070654940c6bd065949fe372874ca4fb023489b526d89b249b293dc08d24c549e635f832d22db45b427f5277810a0f3a2e2c7c70b8949d61d98e4ca33304f48cc84fe8f9b1d3c3e65273835a141a938c2bf04820ca2937c1ad228949b60d48506a4d7165c2e2526989fe45ac3e552678eda1b7a932c08d03e2498e2d19136a4c316b489b525f8b36088a904d22b2411497605686e70b89496e3bf8758a44719643ea879ea43346ec89180ac86730c7419c47178e2e1bfa90bc1a7230d480601b8039031947be29e8560a24b0fdc89291baa3c705bc3d751d98156170c373c6e70f9946f62d083e0a367005402951b18a5e48fa8d7c35b08e9469631787a4a337021405651898b4217528c1c02d247d45d62d1822c8e731ce43d35171836a4802379c4af0de545be19091a4a2c30c8c8ec4723836e1c8a883c1972335433e915921694970c548b74821a2ea45c2282c4f30a091ffe27692228ffb0ebc86747fba43220823fcc31b23c51fde19191ee8fdf487452547ed848a46ba3f4c31523791f9e2b491b28fb71b242e947c9868e46c23d2c4ed23051e6e1a391888f2b00b48b0432f862a0cba110c31b044107be0da81ee83db06d40f64389867e0e2227fc4eb09fd0d4e19e835286b30cf41ac429986320a620dfc1b3037d06f60d981bc84470c6c111429586320a52112c31b0449094e0db8252849f06dc1274751862a441a195c31506550ca618a8328880b0d042024355867a0d521abc33d06ad10061a0840088070d04201449389da124a1e7c4f1079d1d3e3a8874e8e731d4439c46e78ea21b9a0b7c7a502dd1bde3d286f68ee71e943b947438f4a1e52372c7a50dc9004e3a180128e831d0c3a0472b8e861caa3c0c79b0f011f1e3e487c68ee31f243b8471b8f921c6a384c7c90e111f563f787ec8f1f1fbc3c747698fde1da23d5c7f90f551b5e3fc86d68f1b1fe43c6476d8ff21db239ac7f90e691cb63fc872c8f831f043ea478b8f821e2a39ec7c10e791e663ed87988ef31f6c3bc47218fb61c823c3c7e90f0d1dde3f487768e3f1fa438f47018fce1c02367c7e70d9d1dee3f3877a8d131ff434447af8ffe1a223d6c7fb0d111eae3fb86888a2b1eb428a47a98f561452380c7a90a291bfe3d7851482df1c040b746fd8dfe05ba37dc6fd02dd1b5e37d816e80271b5c00946cf8d9e004a92cc45524ad0b4e18b82d285ab0c5c16a449189da12421e8c4f107a1101e1a084069e6b10fc79a5221863e48828a3c4f5228d14262798508a3d70c748f54339835e0ce28f6c31f23d947fe1a491fea34f15248d351bb834246ea8b3c6bf22cd016e2b4805aa38706ac8e151a1868e46828d1c347234546ae2f891aaa2fb0d1c8be415f8352057a8c6c3472319457e19e915ea2f713d48bd51498646452289fc31f227d08b6191822c84670c8c11943e389f20f8a1a7c347069d127e27a849ea4af0d0c1a7439b868e0e6a1cac34707290e4e1a3839287bb13e41ee43db89f20f6a1f0c4f907c10aa619082a8855b0c8415642af86420aba20ec34908390b7e18f82de85b30c7c16c42d7863e0b5a212c3490849107e1a4841e88ef13dc23b447589ee11d2239c4f708e50a9e19082a685570c841554369868a0da21cbc347072d0e661a3839888470d24211446f89ee11ba238c4f708e10cce18e8332866b0c7419a4331863a0cc2253c4f5094d128e27a84a2894313d425044a589ea129288ac3472229140e27985028a0313cc280450789e6141a919c345246547ce1a491f2a383069c8e0514d89ee45328a9c32122a5495605e803f03991f8e3e786028ddf)) (q (ReplayFast.packedGroup 6 0x2da61078b6904d22dd25b4c26f040a2da40968323063a2dec5b581d3042e0c9c4c04d3f9a7e14bc2958b7f041e331a69fd40d0a5a09cc5d2820f1a7d50361398ccca817006c03d5409894e138a8aac4350bb64552a03c4310c0550163138602a80710fc1a65401842e26029fec53327f94ffe02791e50aad4ff62dd855696572cac013802316fd2cae59e802b16554fee16689a6a7f317948f446d9804e0d3436c804e8e2f15a438b805aa3b707943aa86d3057a476a37dc72f0df54fde28b8590a7eb18443fcc51d0b211c6611f935f0e321fe29f9c247047e27fa9f8c56f23194fbe3338610a7db125420e53eb813a013a9f4c57900d207fa99bd3370ab132062b38700825b04b49ea8c80a7cf12245804d3b8a4e34ea9f2c359080a4f8e3bf8764a7c311fc58b4c8199020c84191875f06f54f7e240848911d923fe478847f11fd4f76190831d05914596278808702dd34ee2ee8b6499030c841918c098a92011c0e84c05980a18ac3148d3a980b32043128c8697e715bc8be4bef884e495a5f5c01500f52f9e299835297cb12548be4bab8b6e26da5b2c6250882180a593c5e50c2128ee2299256925b0c7c190864981b217c413243138ade1642168c7bd0b11086655b82bd149104b634d831f0d260c8c18e812d0406083c1058be717ca30145f9821917de09fc1348c090cde2fac32682cd135627ec11a8a6c843304b41058bf304062f945f3820f063e1a943498323063a0c9c10c827317d60b344fa89a10472174c534421997e62f9c1938c050d361a943498323063a3024337864d141226ec11c85d3157104b651d8bab17ce4f745f793df17e60c341378285041a08041858beb181230145f2852b025a1104097c5dd01860ad412880bf0f9e0b0c301412d8a562d94593831f06260c84191831d125a04b4097844122ca26844c9898113760b4414882930436086432491e2a2cb177406182b904a202fc3e79164925b0c8418e892ca7bf2fbc5f38bab16ca05dc0bf8321063a0b84098832702aa24b648782b912594f765f38a3b17562d9434d831f02ee05fc191831d04ee09fc1348bf302aa30245f5813127be243c4998923059a08e45f28949040a48349ee8c04a7bf2fcc18f832327be08145f282cd121a08d449053df98122fcc34d869306463014337864d125608d448f53dd8c9a253251dcbe705062fcc1388beb04fa2fbc144831f06420c7419393dd27be08145f282cd057728ec15d8a6aa7bf2fcc5f78c090d361a4c190831d180a19bc3268a4d949a0aec55d53dd85062fcc1388beb0512302434d831f0d260c744d082cd17ca0814602866f0c9a26ea741c2cd0ace3a0a9edc53323b54f662ef80c708094f5e2ee8602a7ab0c8419193d3807607229afc59926bd4f4618b86310f554abe35e819f048e4aba2f7c41908ed17ae2f785eaa79f18c432c533b804248c499d53cd80de064c09e53cb8c12475a9e4c68d08e94f1e0ba9134a5df021c97753c5a26a0f841c5929ea787059c24953c18252191425153bf8112022c01053bda4fe0cba9ddc1130c620b4a9dcc2fb23c14ede30f82aea76b12ac1c083e521c14ebe1828336a70706ac04693af270644da9d9c4bd02794ec626292a6a75f080c8e153ad83564e5a953c2e7254d4eae17f9304a753122423f8b12a74f447c010825705554e0e3479382a74b096c16d53a3a24211d29d0c617057a18b29cfc48116194e766e881071df14e6e8908472a733185c14c539785fe0cc29cad395210e18a488253958c4a18ac84553938902121c57444918c5e1242935c55324d54e460808476a71f18bc91150b79cf21ff485b83c121d5034e06b80d303194e3620884e2a597269c4f792cb123525c625c84bb095625c29c5c40908dd4e260758020a70f03b40aa5385897212ec25b8962a7070bfc19b5381860646fa9bfc11d05ea05529bec1a909ae140a9bdd37b11fe0f94470537b87e60fa456e53798d6618bc25892c2a63b025c2d0931ca6ef18fc3218522a6e34dc458f5375a6ea2c7c48183ed15c14dd69ba83f707de2b729bac8ff07d623829b9c5ad01320f82951c63325454dc61f28ae0a6df4dbc47f83f112054dbe1f983f5163d4db60c986af00de4c328c2c1930dca1bdc8c2536b80de064c1f992d52247448c0555303823a4c0a9b4c095038208c237ec6fd01554d9e2048472a6cb00c40df53498b5a4d229b1c6cb0a0d4d863178658a6bf08fc2e1535d8e6e04ea9adc4b9098a25ca9acc0f9054d4d5e3b887a0a6ab04640748156a6a711fc5525351820211d29a7c0850106284a911c6b124454d369188230a6970d241a384a0a6930264118534782460632933d26701594d16345868f268712949a0c17d22694cfe952813c8e6f1bdc39b52a7822618c4953813ca67b4a9432b533b83e644da248c11509214ce60be84a4a66f1b4c3d453358dd61c52999c40922994b3617892cca4c30264930532f8412456a05bc82902b64cbc05b533180a20082964c1a925914cbe0289300a65b06a428452ed863e4bb2900d20100414cae9008052a65305f405e5327835a1422992c58f0ba511a63a181150c5e05bc2348490a647047c266815aa4f3068c93c5321811202ea8c5d18b1fe14c7e0d686c322894c761af83e0a6370d6c1b946d781e61b5a98cc0e102714c5e3c7879ea62b0cb4989c13d2623) (ReplayFast.packedGroup 6 0x8541ca8393002a145c8da8cab08ce457c0e68bf68aff15fc2aa4c8f87820ff2004c3c119c2002465d4c658c9617f2605c93d07820f0c65f493da256495c22a893d078634d249ed12b24ae01b45ab893d22561a4434c84550cda2d5c35185cf031613cc0bc84f901764dd46878c3d0c9616dc592493d84fa302a1fec00100da2d5c5ef83fd0a5224f466543fd96ae00045ef94431a4e50fc6118c0700da13d427c83930ac624f4665802b07fa1d4c1a68431229d0ff60da83fc927b50fc92c893c9867085c383493d9a62308c34c869109e605e40c084f50512350c336828304e20b74650815b18d20b34327893c980f13dc27c85350a66301a1fec3410e02177c2ed8c6904ea350a004c5df0bb6317413a8cd0800f176c2188604800300046328ce100da2d5c6478007001200ac6969259196232ec5a9931507fa109c22b8cd10a4e176c3128205183215a41ff43fd99c2496465d8b57186601b40c58179196e02ec2dd80a107f934b6015943124b200ac1d78cb087fb13dc27a83fc991f00046328ce116ae34b48ab8c8f1a4e176c21693e52863496466553e58c4a149c91f53e185063282647c00118ca49645ab91570a4e33849f08cb119762d4c19f85db0506323c1028c19036a1c5c166827118b94f861da83a919e14e4e0638252a62b13cc0bc818109ea0a0c2c784dd270e138a8abc00118ca34b48a79157288e341a652c2831949455e1d49259288e33428a7c2891a8534b68a783af24ae34b28a7c00118ca11541d78d2d878232c247bc535006207740de43fd91ce23dc1fe88ee9a470a0c3374c0799d248cc6034ce1889a50ca632cbcb07462f3a5e3c15509c500060008d22975b13dc27c85350a662eb49198bc6800300041d68c00981718943158c8898030ee46784b8784e209f462a4b5389ee13e429a85330fc72fdc9198caa87ff1c043f1405989ee13e4605923319d9008e27b84f5170d00066968b5709ee13d467c8d3500b2149c8a784270002008c65f83ff1a3e0d248d58c650bba189491f43ff99f234b402c914f16ae34d4000915700472d5c69a8527288a347c3128d39067e13cc27b84f509f2008c2338ce124660db46008b53036600c40ee85590f621b3c1ff93e0804713dc27a84f9000b2c141c08ace8003109c69c8001000a00ac0118cbf16a651141b68d1f19c2176c23393e4a29f33e492b914e9a7313dc27c85350a6630049198ce09a5b348c8958d2d1a72453e1d48cbe9a730eb4696ccf9077e32c2691cbcb075a2f5a689c4f509f2468a67ec6d10ef61014201851107020d4a662ccc509e613dc672caed08fe2bda662c4f309ee2f6e244939294870ae415f8a42973b176ca1c914e96af2d5c662943119fa0e746894b579a262d5c5ce83a3077634e25abc4f709ea13e48d18cfd073e34b492b844917b651346918b5707020db46728467262a513e2448ace97b711540838bda9a7334e467e544d89e613dc27a944d27c22c12a26c4f309ee13d424093e6a89700f48da5449889e47ca36ac6d50eb1511e33384f309ea115c26e544588a250caa21c4f709ea13e41ca8393003614742124a2d847a28b2a20c2830ce550fe27a84f9073701a42bc839a9a734f7c69c543da57e1952a1dc4f709ea50baa1cd2390c0950de0768158a5cf021c973531589ee13d42798b0109f24c5456554358f0e1d52a18c4f509f2468c9ef8b9d078234e2a15c4f309ee13e4a1588ed07ca2362a15c3f309e613dc27c83e91595171619785c50e954c568d1838119f92dcea1a8289286a2e742948ba9087a189498a923f28562dcc5be531589ee13d42ec85db172a2e1e067842496e714a4a18827116f22dcc5c385dd262a180c3e087b6a86b2e742948b63005a10fc1a687590eaa1f0436994351752189498a8b8716f234ec1348b72a86b2e745b1802d0a5210fc1a687550da650dc98a8b87286950de315943584fe2de2a19c4f709ea50ca8f9c5e523e550ce067841ea86309f413f826916c62ea45b9802d088e30962ee80c3069a1d4c3ae8759017e1bb4612542f869246aaa16c28d04a12e1e0f08b6c96cf2e1c9198b66a85700b41418b62a7bf13d427c93db8ade0e4a98ac52909ee13e49ed8b872466449c5b352bd898a0fd403781930d5e0ba412392bd26294bd6322812905b94b0e359862f25854b8e97192f4a3db0bdc8f6529182e24a4247fd3df11fd50a62938b64a84f00d40de54258f021ca2a11c62509155086098914ea83f18e424f541d8ade0e5aa0dc5fd0b0a1552a0cc6250aa9505e28b81cca82b15e41cc54138b6e3b32a08c4dd023e139aa07c11f094d50368aa81310fae1bac8a753918536073a69fd3e30805328e033806905b932763109390990f0da401e837c8e4307dc09282d68e0f06f412587210e0d31f624a91fe984b1f04610c2530f2a0b9c3024b9f874e2e7a53ec1952629101e06385df080d1ebe8b287ae801f003c12947e58e9e1f9249eca7d150212bc49e47bf8f821efa37fc2530e561bfa5ddc0bf0e752ebe35c832e974b48f43024b698a3a18425afcb6904e234fc496826f04d22e945af8c6f176e31f4636802d088e48f48aa4b5f84de09c40848b5f1776080c5d7940117652e96134826f04e62e946518c8704063094a008c4e96d32da45cf8269190609bc64e82031842312ca00c327025a074c191831d2801))) (q (q (ReplayFast.packedGroup 6 0x2de0d280b698d3024c1ee4c618c424d42626c5390a761aa2623c1a7275d30662688c18852f185c14b4c3585f2308e0f892f4983f018402e9136983713fc9ab83d098331024605c11f0945301e0d4850297ff1a7434b85f3243d2ff60bd817302ad2fe62b58522808301040c641bd8a6a06f25fbc4f9011e06325f8cbf1077a0e9c84d4bf1a1220eac8464bed89d613bc5854be9890a11ec5854bdf8b4a148a5ebc69722692f4e11f808307ee448c8dd4a4b8d7e292a5dec08507de165c1e84bb5835e4d8a5d8c4f5268d2eb60d680ba975712ac8dd4b958bba09425becb7d28922e545d58a3b1a3d2eae5ca805917562df42338a3b031605e468780bb28552e5602c8bab16fa13cc27b8179030213d42548b9508ce44ac0ab8bad097612cc5804bad89e613dc27a89650956259a5cacbab16fa51245ca83b91a152eae5be944900b215346898a3b17562eb467a839f1a152eb6a248a3b22562eac68984f309ee05e40c084f508ce2eb4678848f160212ec1d584b912ca345c583866902b12eb6351869109e613dc27c84fd15960f9c2ea8b089757344c68f8cf908ce1a8c34884f309ee13e468783cd15960fc42ea8acc97531dec2024b8788ce4f625bec05906a215341b94b79818617749258d3a96cf0f9c4e14b6596ca10fc2208cd096cb10bc5f7842723e610fc65d4b4385560cd43f7405980b22cbc2a6810700011f8e92b837c8d4f13dc27c87e280b32d0c5fc803b00b2061c34881790d3e09fc139828516da0cd41558c91186a0724353818b0d2215340f08327045e0814674924717552d0e27b84f924662ff45a185bb17d12d0e27c84f724660db45fb854d000210fc294802d069a1d54369805916a61554315827f16d901665b2851b09ee13e42a680590a4e2d9c919836d17ee18945a14b7381ba00025a1c059087a2d0c8c18000968713dc27a85db0bba2d0c8d58b7296cf2fe401d805916f22db42a6800104d22dcc06185dd16fa34ec3e780bf04a62d9c1668c1a96f3153400080dd17f2016429382b10c4e2e1c145943b16860d042ed84350c062de43e74b878d4e062c0c3869f04de0804155822e96f3189c2a6800101ba2d4c0bc818116ce306c5bc83ff02aa083c6744b67a87e08141018cd519d20ebc5b34b79992205e41588691066a1a640c082dd2426078461a4b658a9a512c5fc803b16ca2dcca1d8b8716862db400091f5253a085413980590c4e176c12b825916f2149c21a860319561f3c1a1870d0042148c02a81f30ac607b460d4b798bb614a40168433247d2d96a258bf90076061c34f824d16ca0aac0e74b65a8962fe48fa8bad04fe01642938bf90bba2de405f87cf16c92e1ea258bb096e713dc27c8b7296fb09dc6484b79851a0a6c63080c304a12d4e5c38b7d16f214cc29a8531198a2ea45d680dd020e2d4c2308b2f06da2ec65fc803b27212eb62a68000975313dc27a854d069246ac0008b538a6614d45c380590c4a2df428585110c061f3c05f8531020e2cbc5d48b5306da2fe463091f5018650b25d4c6250a1614448c14b8784fe2de25bec5330a6a109c5c3805923e62df45a1842b16a52e1e2a6844100012df621385330a6a47cc5a18429147634e25bcc54d000214d4299810916d92dce630923317d92d0e27b84f917fe48cc66e4b2f89ee13e45a19233165d2db627b84f918ea48cc5f84b6789ee13e45b34b63836a085c3f34b1d88ce2c12011cb73170500065b18b570046000458e820f17be28ec5e18529191e2f4c5d684f509f2468c5e5856506820a141398bbd176a06dc2ef80c70dfe0b341018bb0963b2d8c0008b1d041e2f7a58ec57d16c613e400084f517c6468c5e58b6d16ae189413b8b1c96db2d5c5b1800117c62ee431384f509f2468c5e5820f04162c765ef8be30d321a4427a84f9177a19bc3268ae507022c725b1c001041e008c00081510d321a4427984f509be138c22b8d22927b1ec42aa40018046000449e8b62963710b45764a2d8342449249ecb7324b22e0a1ffc1b50a4a3202011c6990d220ffc49e9441127a0ffc0118289145a350c69a8651194928b6516864b0c9e4f82516cd310c9a0a0c64d4023927a0ffc0008b570d461a6434881790302173c5b68a2d00462e64698820b040616dc19b8c9b183e0b7455c8a83064e0b345c34a2d8d46062c348817909ea2c6c2db8ba30416080c19b9137145a2aba011cb6d09ee13d45be85b71746301c10582031a2632846118d0316f206d419f8349235651140118c691996176416685290e2d2df62798b7c96db13d427c8b6d189a311c1d591a3186d2df62558b2096f3340c2478d26927b2f5c1ff8bdf00022d8c27a84f923460eac5e543ff80020ffc1078b6287ff0ffc1078b9887ff0a2414186990d2219c41ff83a516ae13d413e820f17062df45d48b79288a193c3138b95091e2c721ffd3df05062d5c34c869109e613d467c8c93051209f43388d0718ee193c3138b2307fb12ac58e4009818e177c37f400180024f7c00483fd00022d5c605893d17c61894a1f8bb10ace06d45d685251a5a109c60c844917a60d042ed83fe981700241fe8c0b197e34b692b8c18997f114c60c4c8f889647ca60cc3c11785302e1fe8009127b0f0c5eb400996ae0ff42928001287e13d427c893d181633840048c8f18322d4c65d81b50ace0d043d491710ec2) (ReplayFast.packedGroup 6 0x54e6732809d1b9154de1c08e80aa6b1204553553381da0572943c4c3250d54a6a94887d05ce22e2a98c585279d54be26a8670aa5b411482883a7209153f635c94fcaa571c6c398552985ca0ba443d552387d22b6a9f9d3f32a462a62a93c19b032221f2a92d50b047628daa91c23b1435548683a862520f1547e2b58590aa3b0bcc16e5109a2122352a8dc6970d1e083c105866eaa331f54329551787e22342a18d4310041545634b94db243d544e1ad8c60aa230364211550f847e248aa86d31129e552fe12a94bf05b5542e55c823f14115426a8482c3057a22d2a84c8d3056a22da60dc6b11835541e26b92c8aa0b007403d550382e2141a884c8b3047a241253bd50314ee2adc11d8a3494ef442453b55039206442446954878d3a521c5ef4a2588fe2892a5bc489296d540612c85f2a72717749c954ff8616039c0aa54618d2e1a74a304225810e0892a7ec6ad156953ee42782b510651c1e01a8706a9f33bdc2dd8ef0a9ef0bcc12a8720a8631a9435180d1286153d60d6808f0175533e35e832a87fb0ff4a6754f38d720caaa78c94714ce0b9c55a54ef85c629c2a67d35b16450ff69ad83fca99b033c07753bb8d2e1a3c267860f0ce10a560798294a7674eec24484811611288651094cd2766533aa66d4cd144312242408a20a99b533c23f94cca9db15041b454eba14a16dc85151718b0a45c2a71d4e3094d53a62c29222a9cf023c1ee54e58d6e1ae455854e3894a10442734a5b8116012210cca5b0431531e02194c6a9c3103423954df89ce138c22484a6a9bb069403c80b4a3cb05cc8f24a69957225241738a68a9b70c34305920ca74751e49d1549982e65262a6cc191128d535e10780b8a99b289411e8aa49443533451054d584260b6c0ff5363a6c60fc41f38a8ca9a71a5c34e85210be6104c01054c78d4a1a5c351868f298d53462b98396a99f2c7c559823d14615336584823d1541532e02f805d031953261f983e51121531e8f881d0a98b11e455254c388fa232a994c1712651530612a91ed297f05ec15554bd86920d0c22d537586924dd2a5dc84707ca20faa5cc01b01dd52c624494b0a92f05cca4b54b789022882a5ac3eb13f952ce1f3838121c952c62438a96a5630c0c8e542f585ea0974958548189a25202a57c60b0be552b615e882aa95752ac64e834523ad52ae1a491d6a953321c1b954a788e610349df54a5882a17caa51c5190a3a16baa50c3012395527e0b98508a93b133c8bd544d8c1e51325ddcbbb05d9526e15582a901fa0732a4cc1830179525e0c180baa92b102c2394009836e0022a49c35b08dd524612a82daa91f0d2c1bc548d84de19baa45c5390ac1522669182e702264d72a43c35b28d92f7e2d48bdea90b097416d54839e6e10ac78c5481881e302aa3fc27f0cdd51f634b869d081651ee30685f2a8f30d241a2846ea8ef0404157914d28eb0d242f885228b8f05cc2e3547384b20aaaa38c41509bd51be12685f2a8db102c237546b8a4651a6205914ca8cf17e432b544788ea511c237546593d612244f854639a6a4bf47bc5461894e05ec23b52a58c5e045432b813ba54a04eaa2fc3e51835495694e9254993701bc1748c9aa8bb038409f529589a64a52507c3f307d2283a0d7c1af0a11516e08082aea5d70c049755459833a066444c54578d6e27b2a2ac47f13b5514e01e83dca8a305c42514a5b85860ad452d544d89b619c2a23c0fb0845511624489e6a88703cc14b516d8d7e45b43a8544189961292a1fc47f15d550ce1ad85aea86303540c6542d997e16e47c382171f6d444e8898e6b1cc20e9c73151298ca2193484247e7a2521f9aa13c1290242108aa10c10105593eb62188faca81b14dca13540582e645129f2c19527c30ba43f441618f1e1d1a0a0c115267e4d8209fc13f02c205028d4d233235208aa9ddcb1f276711fc58753af890226c27b1d11b20ee16dc83a4dcf938a0f944f34d759ec6373c0eb8d749ec7078c0ea8f62a72326dc15a899a91fb122447e538f93da12044ec5375881a00829b6c47d15454c5698a8afb090a2c7a9b1cab107ca2a3a9a8cab3090a2a6a9a3c04703994c8e24488aca59f024496748df91be0f9447e53158912121c57a53038b6e4312978d2f10b7616e479f52f19e6216dc79752db8c2e03cc8f152d9807600e4157424984921c7c38752d5875e0f3a36cc0a30db14b3e030822aa3cb060c05a404fa3ca013a95dc1ab230d4ac608e82daa4ff023411552718f421f1c2de524b834a0552923c02d088e48fe2ee91b0a42702fc12951fb8bba030c12951f5834a02d28f9c0c3172900261a08008973b10d45ce4717867e1c5a8ecc23f23b145be290916e98ef186463b51ab8a4e5012632c52b18c9460e295940ca2e312b49c747198b321c628b2c1972765455e1fa936ca29f067c9585125a7aa47ea891c43d19212fa62438be897a706845e9509b80525082848c31b22c93de604392f09a730be49674d35822e4aea696c19f25b1349e0cc92708bdf18642f74d2385ce4eea68fc2fb2605341e0ca92da99d306a49914cdd832e4b52282c6c30a091f9e0da87e68ea31afc3a84cc5811e46f265fcfb1042e3dfa652c17102fa02ea650c5330a6a3de264dc3e9010a067c3f4927f014d324e02b856703d93246297834c990312541cc4c778a424484010836308e9)) (q (ReplayFast.packedGroup 6 0x4efaadcc575072556de23a88feab6b136c33a55b38d2e1a2c2e755b18abe464aad7c30d0ce956b634b868b0ba51c763b9871c96fb2df45ab55a58a2e1582acec3e7138d566eacd86bd048e227c4469529279d566e4dd94f113421abc9e745bd8702165c3578585096218bc2de87cb0e861dcc249958b82ce0f3aab9c909123608f4487556783c2075c7ad554385ca2432a93c133026e3b1a9d2c06927d24e9401054fd927e29841738a92a9e3243c4dd82e7134125e61728978926f24dca78422984525602a72c6bb0d622ae2a5ac23929695136a269572a807263411e89b8804b0094a0151558a5645528c1c0292305455e11f915683ef07dcad254db82a255eaa4ac6b729f952360cc9526a9031864a4a54738d6a5392a20c639288151b631a94daa887186ca395421857a510a9a3c61928d9448e0139122a61b18f4a4042f58c7e0bd294ac639252946063109420a2c715249a345ef81f617ba2bbc1770aed11a627684688dff06dc37f4e7d87ea4c325fcc6730d2e1a3c5fc830d0cde1fee30792568fc70eec1d08e628ce72fe43f185af2b161a7433987ef0ff6550ca469581055119ce5fc85af2b122fe434b868f061a19bc307860b24de1a94351869d00ea19cc1b993a30a72458c5f48bdb10b519ce34b868f17f20c34337860f24de19cc03c84df0fc602cc05880510d4a0d14ab392b529da03ec5d84e73a30239f41d983bb074239caac4d5892b360ecc1dd8e60ab3739941e09056ab1341dc82f83b51cd550ce1d0905497f350cc30792570b1e522c5fc8372a9573f547e583bf1c912fe6a19860b068a15045fc54338d1e49bc102820f0d2e0c34338858f0fc616bca4580512b16191c34e94972b3a52ac928943306da495c92c8475089228847ed8fd71f9239247628fd30a4e00a4ac454338b1e522c2b583732afa50cc51054ab8d2e1a8c34791252956566c1a28372aafb3f447e583b51c9155761df83b11cc951fe314862b203916be2d7858f28fd3ef68028ecd20022de47de45af8b5e51fa85dd57d087a10fc76b4fc59daa406c7e28b79203d3a1e2b983929cfb39f41d183b5217539f673e839d1d0d5526aa491d68b5f4e042d7550193d251c624089d68b5f1f8c34e820f04d251c42d74af7848608d423f8a228b5f522c57b87e32aba09fc347926f0ad60b242d78c6114421f8c164856b2aba09fc2d7820500a249fc1b994ab86865664a804af784d21f8c107869d15ee51c62d69581292e0abc1644af78592557413f856b0afa0ac4a4584a90d1e49bc3f185af18c24ecc57b922b87ce0fc4867cacb09022b722d7c36d0a820d14028868f24de433c2d78259254251c2867c541190e52ac2d74f39a19e48ac21f842b1e7150fea1f8af4ab5747fc26994cca02b405480c8fc116f23b42ac0c03b2b0156a634b869d08ee569e0bd84a29cef10d473b55a5824a547291ec52f005a111c91e86069b9f0ee41df8ff096cf373c1f88b66ab4708d41218a1a942308d45084777861a483236ec7770db9568613482aeab3f023405a45438a86072aabbc1f12a3916fe2df955aa87f1214a1f544daaee08d41218a2e95ef164c57b944d29b2555c9349559aab22aca934c6bb24d2170aacdc69d2b35567634e87ef0ff6566ea3982ad0a86479aaccc44924ad55ceab989b4a8ab1224a2a5557aaae556aacbc2ad04c9565612a9220a4e31aec93884feab2755d44db559188ea2882ac7cd991fae07747a3548d8d2e1a3c139948ca8ff1a5c347827728fd1f361f38adc8b7f1f342df5281aaae4a0257bd35117d2292c57b523f8c4a48faaabc7cd2aad1f8e3f180b8ab1b14bcac4558b83560c0c8f5558982622e723f1c7e32a9e5452ac3c985135e08f44e755859dd63bec2188ef2ab073f2c7ec83a71f9d1f8ea8d948b0c1e1f8aa80c6970d3a150c0e795812a02475aa38c6970d3a16b48eb94ed0be651f4a3855818a8607328d8c027236155feabf8447086641faabfd061086a41626b4c5db0bba36e26b2d57f1aca35a42188d6eaaff55fc22384331c1155fe6f784351bd155f67fb84411d9155ee22694ccaaf3176c3025577956208e45015575934e0b8c48d557393ce08f44c455718d2e1a3c337860b243d55961719564aadf26d448c82e3134955b62d2917d29cd2bde5ed8af6a207440c86b842d2195440e215843d220555ae0168447236154462f89510aad30e841d98feea9b3066ca6c55678d2e1a3c337860b17bd55960898a7caac7183c26f4a41857a2902ab0ce6b074641b29a8d4b126a153660ce94d8aabf0fc45254a5985862962a7dd4ad29f5557634b868f04ee09fc33854af8d2e1a74a57555b8d7a0cbaaacc481154152b616194acaaaf1af42e1544d861e1a5c347944caaab064498c45bf8d7a16faaa9c1071dd1554635e85bf0f9a4a02aa7c34506860dd249bd54f05ca0ba449b554f95020b8c4ba554d823a552e17c82dcaa930c340f8825d244104ee09d8658aa8f033c2f955458ed21e7aaa1c30d0d2e1a3c3378cdd8c16475a39cccdd0e720b5252cc2b514b1538e09194e28e0f14dc383554189fe54fe1f89370aa7b54f417282e9127554f64bd82e31509549620784e6aa170ea483354338a8250ca8ccd52911a942dea9282472a1519b6267866c9cf306848cc47fd9cf242dc3fe83c3077e42eaa9dc3a31cbd466603784bb2331) (q (ReplayFast.packedGroup 6 0x32bc1d88cf698fb0e741cf8cbc98bf33ec1ce8cc298b723941fa8aea83d713c427681ea98a3132ca81944097930e846644b8b876210c41da839d088e33dc5c58bc929b633ca622d46107b52f9e31e86410a452f462d09134978b23b41fa8b08972f023c1f04b93957a2b3c2fc8ad0970b4f8c1aa4b518a5e34125a6c8f30bf223c249ec06707311ed634e83d308ed1e163a9877b088e333c5c28d248a23023c8ef43f98a76186429141eb95ae17e456c405796b6015c1d985b50a4e07ac1d083f9076e144449e8ca919a611241a745118a4e24f466f43f983d62d6c02b83b30f6a1e1428883f88f0b10e466d41eb96b6015c1d981eb0f6a1e141db83f88f6b13bc2758cb90c4a10b45a8848a8f0b07ac288477980c601ea288cb5b0a221d8e220842d24b22f42288cb5b0c4a015c2da852728461e2c3c387b70fa21554288860287f33474216876283d7015c2da83a116b618941d98527076e0eec0f58caf197a2e0424a8be50a3a31f4699878b0f0e2f043db87d10882155469d851118b646ac1348c7083d7015c1db8b5b0c4a16d4293925706da11245a687b51889015e02b83f903d6495c5ad84270ef21124a1187850ef6333c5c2c20f17251de65ad84270ef20db462883430c4a508c3c287870da232343e88be708a22e145e28d3b18be03642f88b97188210245f9839f19a52e5e5ef83db07c2018c5b8c09700411de6213834316b61894a1187850ef6333c5b8845f172632343bc8c17172e0d7c1ae85230c7a45ec24f80cb00ce00825cbcc41231a127c250869502f611ca5b8cb5b084e508c3c286d117ce1e1c3e88625068615342288ce7172e2d845c28d3b16e20e7c2f88b8b0ade148c1b0835d1881339e1a1837b0ef21044207840918820d7c5ef96090041310627884ef159d1de627884ed17e601c4280868f278e2b5a0f5c05716b6495c213942318821e243bc81eb07723112620d257084e2d6c22494230f0a1e243bd8779199e07ac6204cdba86a3236368877b17ce333c66d4c5199be30c65f3960b2845305e2b6856f093d1d8e3b18d1c96a331446674b4d884e2d44a1184490f0a47fc5a64b2d88822cb23bac44117a91b762b7852287f30fe4697805716b613bc27586250872122c3c286d117ce339c36e836d16b11b765ad84ef09d60fe469784390c4a122c02b87850ef6333c692925708a2041c5ee43f980ae2d6c27784eb24b22f74312844109161e143bd931b24ad015e02b83b500ae0fe45ad8ba10dba10c4667877d0f0e57ea36ec6dd073a340236ec3b106fe34942938d2f19d6125428e8d3317ba00b46a043f996b60ed41d8820f073a0fe45cb86dd172610c43b1cccf0efa1e1ca1146dd8a4e153424a843d1a8234f4016844d16c10fe610783b51715015e664820f1702015c6548be70ec61de461881eb89e213ac2dd80a107f1015e1078b8116b630c427884eb0b7602841fc8205041a015c3ba8c17191a2f0438680bf03d501c627884ed09de13ac580835b15a5015e01484f109d608141068c31182e32342dd80a100ae04c41fc86dd00e107ae0f5827118b507ae2ee9365059a093c5fa81eb051a085460455fd8d8614023dac4f109d6028c0f183f90f6a1572afdd423087210b42208d2f1a4a536c5ee542389de13aca11543589de13ac3c29422927b14cc5f386250da224f298dc4270892333c692525b899a301a63ec4ef09d618942458427088210b45e08c7d197147fe3bd8cce9a8313bc275843d0c4a0d34a1a848a9a7b13c427684ef157e4c6c5734d33889a47fa694c44d18f93416218834d24b6333a675cd2f174234045f28d24999f13b427785db08012f860318020974f01840104b5b96b657f46674b5babf62f845d38371020e2d6a628c77b0f092e9e5d38b5b2bf6041c5f04ba79a7a0d0cafd8be124ae0db4b038ceb1a522f9c22487631a661de41dc83b7073e2e9c6a08d0500c615bc5f9918d0822102462884f109de13ac1fc809b00f6301caff8b08ac0f0db4675842f17ce4f8cb03560b8f161d92b04c05d00c644d25f3c4f109de2f9ab03c4ed09de03142014c518b763142b02c45124ad580e0678020ac031b1c28055ffa63a0082afdd5fd199e57fc5d392591a660edcafd55ffabfa333c1dc92591a651ed63bc87b4abfb0ed45d383b32bf7083c6a055f98bbe0942afbc6c506654d96166821703d5476e29a875323b61c0c9b255f58d7613faaf9c64d0a56162238ec0870e3945b60d1916cabe3162c291541580d250529e3d3c70a0557be30e8474abdb104c29155eb81a611829aec11326ba0b52af4c095039d02468a08091072d3ffe80b8fff075e3952af3c4c5096225922f4c5ed0bd21aa2af2c6190d5217b423b4091812244daaf1c53f039d57862f185e10d512e562ee80c7172a509420255dfa2fa190c2bc82dcabbb039c91855c9961a0b9453d525f810e497a997d27b0d8e4cbcae455db8b1e17422e1c59707de170aae8c19f2ba1576626a8500abaf0d6c8d795d583060f82ae9c19f009a0904ae8d3bd0159573e123955aab9b0d6c9b955cb811e4a6c66255c9811a2eb2ae3d5c31316226c11d89b6ab8b151435455c3ab86091c11e8888ab87260411f888eab830084918803b046156fe4dc889d048e27b2196c19f06591c762cd92ef0e3a088aaded3bd01554abe1f792aeab7705d40be807929fe) (ReplayFast.packedGroup 6 0x44d40478b6118be0dbc4eb804d168a0e7459f4353824e01c427784eb06862fbc1a98b5506b60d7c5748411081e00845ef838d012644d25aac34309de13ac5838ae90822103c2248bdf19ce0f841c68b7086a713bc275812700ae01c45f78b5b06a62d541b5841d15d22e6c2d4853b0abe0f845848183011e0fd4adb4b9b86d60d0c5f38ca906d60d0c1c5838d0a462e6c98e856097370d0c010812322f6115412f94d32baa036a5aac34309de13ac1bd8b55020e0d6c1af835d17b22ba45f3845519be128c1c68d2686a713c4277836d06e24dcc6718d21199e1df43b0835322be14c494e8c0296c313bc27588ed06b62c1e20a8a4e824f13c4275885309de2b2c0388057024e2d84583925708122a7c1b0836b17ce2d5424f810708aa2f625b0c127160e13c4275885309de2b2c038805716c22b042048a9f06c60d841b58be716aa041c5ec92590946019c6934b6197de049a55fc417082a148c1c88020824f2c1c27784eb09e22b2c0388b5b06fa0dd429e836317362b040938775887a10e42168cbd092a32e2093c4f109d62d6c0388b0706fa0dd429e84ef15960d8c5cd8ac117ae2d6c09384f109d601c4583837d06ea14f42778acb06c62e6c56084390eea350420b8b60824f13c42758853160e0dd41be853d09de2b2c0388d41082a2d6c1b18b9b17ce46ac09384a5157e56ac56f4abf89e213ac55f8ac08b7f090c2df51ab89e213ac4298b0706ea13bc56580711a82105c1b180209a8313c42758071160e0df41ba853d09de2b2c1b188531a7b2f9c2538d33824e349e0918020973713ac278885317ce13bc565840908b6118460c84cf1736129ca71812700412e6e27884eb099e2b7c2548b9b09e213ac4299388973713ac278885317ce13bc5658c1912aa037420481650722148c1fc85f3049a0974a448a6e960f13c4275885309de2b2c0388057160e334c54f836f1986317c1d983b51a6e4fc45cd4cd389e213ac560848715b92f5e55f8ade96c301c45ad84d319a52c1e27884eb10a613bc565836d153e495a55fc5f915b92a7e2049347271611c434a861d02f644842918391094d293e5ef83db07c20e2c0c195ef0a450c3e0bd818317ae129a0f5c17d07aa129a038c4f109da13bc275830f03d62c045698071083b11c423781830d3a0f820f5c4ed09de07ac58284ef09da10740f58b0716b617e4506cae70a0b13bc2768b070a0a46b454f937d2bce28320f5c41d235a0c3c5ad868109e213b40b2867d149e11cc23781730a06451425486c703d6135c55f8a8b12a62b5c56c8ad505860ba42c28b03a5820caa55fca4f061e524a0f5c35b03d5293e187868d228a05cc238850109524a5c937841d235a0d6c27884ed02d2059433e8a8b12a6236c56b8ad912cb0b0c174841fa79a4c44195441d96b615dc361926f228a1074527835b09e213b469e441d89da13bc42e88eb07ea2c0c69991930eed0c3e27684ef061e107455f8b070aee49b43618ae7083e2594937801b019e23ac03d80e100de2d8255fc30f235a13bc276841d153e015c5ad868702ca14143638b05160617e4573937d12ca0ba455f84a90c96140caa881ad048e23aa55fc4ef083a13b45ad830f0a0a2c142fc8ae7235a2a7c506c4ef09da4df44b282e90d8e2c0c34081650b0a4b1c12189d48a0b46b427784ed153e14049379297095223ac4b282e90a0a465c3a38d2713a914160b493cc883b0c3c20e8b5b1a820d6c28281eb09da13c45ad830f083a35041ad8505157e46b4545846b069213a40b4816502da19f493686c32326254c280926f228a12a446d81770d520fd40378ad52632168c37a9197141a1b8c3a3823b014a0434197450596b60c3c20e8d4106b613c4276850515b215de36195d88a0b13c45ad830f083a35041ad84ed26fa254c8d68a8b05d214140d688db02ea102c235834902d219f41fa806f098a2b5453e86c7243e08ec2bb926314191416278835b09da4df44a991ad15161a040b285030a1214142548ad515b2161417492c7048627026a0ca4f1a82140c28484490ac20dca6a0d37d235a13c4276816902ca05cc0ba81ad08ea1a3434e85012bb20f842548ad915162b5c4a988db05d20b0ca8693cc949f13c42768a4f02e605d423a869d07c234f655f848715ad293e8a2868d0d1e1b0c23a95d503d5107628c8d33228a1a34527841d06c2511a527cd33228a1a3c2848517235a13c427685050b2234f49058361030604041f08a4f15162b6456a82b5059216146424d3d8a32145c27884ed09de2b24212835d00360e641ed4d3389e213b4277817302ea482c5648bf586ba16a41f041eb89e213b40f58abe94af10f4661430f89d613b42788ad309de2c041a48071061e2bc4206948707b60f840328b70861f13ac27684f115a601c49b98a2909de2c046308a5716b6109c1878b1507ea23d404783e10d3a11d4a63925713be06ec21e8bf4861f109c03884f109da13ac56984ef160216848de83db030601941cc8b17235e15d42b785f90d1a2c6490a866f061e137a682c3db07ba1a7467dc18308ed33de1ed83dd0d2e05f42534cf389de13ac58484ef09d6539c1fa88ec99d718e42534ce787b60f7434b933899bf127c25086972681336e09492b699a713ac2788955084e2e2c07080ef178132a6253817d07b92e4e27884ef172531463618c50991b))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba42768b01099e13442df860d12ce2c3422984a90bea1a040b481650cfa195c3f986f7279a04f447683b507760e8c6629189199232bc29e86868b7f239427784eb00e22ba42768b01099e2c3402b84a90bea1a0433e8b090b0a0fd432988ed0fe21f844eb8bed0d0a19f427784eb0aa618b42df82b125762a82472c501158a239426485770a092396562807109de2b3c57583f524de2392567c0570b4213bc0388ac509da2b9c28084cb09d2184453895e0958b45140b981750cf51d8e2258762957f12543b149bd81c226f2538c1772289295e0b5816c94ab178c2f28c0a942b495c7394071890e01c24dec05717ba0ecc51d8bc092b304a432282da80e301c44ac8bec92cb12fc32b495980e2015c2fa868109da05a40b2867d09de46b4280929711af2c14552896b09962c4c187c2e90ee901c60388175061e121c8a284ed09d62c5a24dd25706e50f661da8ba0861f01c41ec849b11ae1e141ed838b0c3a0c3c02b47e5865e1f94316494f868e293a46bc3d900e2126c20e87858d2a11ac0f5449b8312060c27486a906b611dc24d83da87b301c40c1869d07b211d236ec6dd0f09201e44c83f513cd1e1665e83b31a5d049e89a8a570b42547c093477589864cf494346dd87620edc66443678b520d9c1f0407180ae01c433986dd0bca1d8e1ad841c8dbb1a74213835b288d1a1e1a386dc80e301c4339c35b07c1107e0c28472861f0d1c2f2852282db332421584371a4a1254697416b876616d4661407180ae01c42f2869d28f22f7a09dca57024f34041ce8cc880e31a7420e847307a60c3a02bcb5b00e2049c09d8057228a05d40b5816d0ce64a220b6c16b024e015c8a2817702ea05cc0388501099249bc09d84e902da201c1a9841f0d3a2f7c20a8472883f2f9c35491350c320e2c291416d82d6049c02b914502ea01c428084c9099612a494b813b235a0fd4343876302da107c57e4763883e2a62343c95f083f0d6c8de416d8d0205a433e82e900de4f3453e86f70fe619642be914b2b9a4fca0b5c12700e2015c28084c9099612a494b926f235a13c40b4867d02d62a1c563894f11ae0ba40378a7d048226f20b5c12700ae01c428084cb09524a5c937813b235a2d6c278816b18c225940b68297890e2b920b6c4f102d2059433e85f91522255c52982e9056a107a0b5c16d16b601c409380570a0205ac8a2817702e605c409d84e9068a482c5f384a7082a11ac90f86a882db049c02b80710a02132c9378b5b09e225941fa8ace82d712543b1877480af04ec09380710d1a1a2ca3c80570a0605c40b984a50946482c23a8363157d015e038812702761a3447887850d861b1c8d6805709e205ac5438ac7158a2b0c2c285bf137905ae0388127099a12a43c286c30d8e1a2c8d68b5b0d0e13c40b4816b02da19f45678b070b0a0eec2dc8a9315ca256453e82e105c629c409482db04aa4bd4611824d14aa07a450a82b7052e54ac1104b0789e22d6c09386c30f0a1b1c56791ad00ae2c1c5498ae5139216fe3438165058216fa583c4f116b6049c361878500e21b1c56784cd235a015c34381650bf22a444ab82e92b3a090caa84acf95c617e45704a5787420ecc657496591c617e447048f189924d9c0b985028f0b04ec207c68f0d1a575a1a9c51906ce293a09dc12700e22d6c27884ef02760d4c34786c70d862b3c5898b0f07ea161447881ad07be140c24a831309922c6c6924353824e01c45ad8501099613245c9812700e21404264813b09de2bb4093914502ea01c428084cb16b62fbc3ba91350b4a16842c88b8b179232ba09dc12700e22d6c27884ef081e04ec2fc83530a024514265817515a219cc89a435396b604ec2fc840f024e01c427884ef0d8e1b0c568835307be19ce5f787748277049c03884f109de04ec55e84c90a02140c36381ad159a0fd446c413b881e049c038813b099252f42808503268a05c40ba838b22f64a7c1f0413b80e2049c20791ad00ae2d6c340816902ca19f42778a950ce61b1c3618aeb15de0fd42c288e5011e06b41ef83e10a06125418984a9099a34dc4ad836b06de0ba46648b590276448c1da87848ce713bc8d68a9502d2059433e850124de4a5c25484cb11ca256c4b28aee881f049c0388b5b09de1a3c280926f099613245c985a118b60d4e2fc8b4d07ea2c42093c07116b613bc275812706a6103c3ba8b0706922cfc1ad8a57226a16845848b0b0bf22c3433983f516c1295e52b812701262cfc583834906be580a52bc071024e2c1c1a4808f16c2103c59f8b5b00ae0d4c52b836f165a028c85d4b3f824e2d6c0388353081e1dd41ed83dd0d3a16840c191af19e52c1e5ad807106a6103c3ba812719ee2d6c0388353081e1dd4093834506be0d7469e440f86a6049c03884ef09d6103c583834506b60d7c1ae8ae917ce116c23081eb0952133c26880dd161a259c59f838d27112cfe27784eb02ca336c89a8a7b0d3a2f7ca379488960f103c093807109de13ac20e8ae9160e0e346344b0780e2049c1a9837509d613bc20e885f08c22cfc31e8b0707c246f434e8b090be60fd4066933111d92cfe5ef83e1160f023c04b8052881f0d4c093807109d213bc2758349167e0dd45838ae90822103c5ef83db07c20e3424e81750312480259fc34906a6049c038805709de13ac1ad835d15d2103c5ef85230716) (ReplayFast.packedGroup 6 0x13ac56984ef1596214c282836117ce05ac92b8ac102da128c25384e70cce198c13d806305a716a41ec8cc884f713c4275807109da2b4ca6885cd14ae2b6a0b5c07109e213b42758ad310a613bc565850506c22f9c1b18057081205ac2298d33094505ae27784eb09e201c456584ed15a614141b188531a6613bc27584f100e22b2c2768ad315ba1f949b3869d0d1a5204204914d14a20b4c429850506c22f9c0b6895500ae128c25384cf0d0e481c56f85cd0b7e09ec56d92f502d619a453747e589d613c403884ef159613b45698409229a294416988530a0a0d845f3836302da255402b85f50d0219f40bd80fb0946129c2548453099e450456f85bf17c216a432987f10e5e508412682df0c1a09ec53786870cd30b9c64f45bf80e231c41d983b5190a4fc45bb450580e213c427684eb15a6214c2778acb15ba121c54f8ac085a70ae44e1416d82da14642df416d8cd2141427884eb00e213b456982d309a62b7c2688ac10952047c42984ef1596015c2fa86810cfa2f9c29185e50bc2503c8a68473231a450452881730b52473c329816d14de1fd42c8874f0fca2a3418292e88fcb059433e82b505ca0caa334c4eb00e213c42768ad305a6134c2688b6900ad16fe27884eb00e2015c2768ad305a6134c26886108b530eec1d98b8085a70b4c282c4f109d601c442984ef159613b4569925718322a7c1b08be685a7015c03884f109da13ac5698a55023e214c2778acb0d0205a40b2867d0a0a1b740f5861d05a60a1c88c920a85a7057416982f914dd0b4e2be85f502ae05745fe81a705c219a45468adf0caa1fac3fa87350e9e0b4c195824d05620ad41558a508a0b015c03884f109da13ac5698a55023e13c4275807110a613b456986dd18fa07ac28b918d191907ae5f386870949049e99f865680e301c420784ef0b7e13ac42f8505024e01c4347805703d616a458483f511da023c9e245a98d8218420f5c4ef09d616fc42f8505024e01c40f593450716148c2d48b090d8201c42df84ef09d607ac093885f0a0a4d141c585230b522c2434580570fca2b3c08f8c0b01da113c0ac815704221b723f2c12700ae01c42df84ef09d607ac42f8505268a0e2c29185a916122c343648aa112ce13141748285193107ae27785bf09d6217c282812700e21a3c345805708a6112c0f5838b0a4616fc038868f09de13ac1ae83e106e6023c2af8bc48f6b1324308478586ce50f4a7945bf8a0a01c436186c70d16015c2df84c9268a140c1c581710b22128c22786dc8b7f1e1403844e985d213a2282c0710b7e1b0c3da840f0a091ed603885bf0f0b1b0c09387638c22015a342c1ab066116fe03884ed09d613bc2078b0086cf015c2fa868502ca19f42da85b90fc90d4e0d6850285eb0b0c15e8a44824f01c409386c305ea0d4c1b344e98cae4afca79436789de13b458284ef09da121c506412789d60bd427680710d1a1a3c02b85e509de049c58042f580ae1794038868b0d1a13bc27582f50946302c0bd836709d211cc574896709823474217842b17aa44ac65e44e980e21a2c02b85e505ea0f5e25181710a050d9e306805685eb015c306807100ae198c345868102ca19f427784eb06a60d9c27383d7161a2ba42fa86c916162a8417a95c912ca1fd43a7849d858653ca0f5c3db03d644d21ebc4ef09d62c245868ae90bca1474a0885910b0a05b425343d380de29f21b3c07100ae198c36386cb06a614742c884cd00ae17d434084ed02d2059433e84ef06ce121c46b416d82da3494895842f17b90d9e2778aef15da2bac54a895b0b0a0ba41618c9f04f632121a9c07100ae1794347868d024f0d6c67d83e080e3015c09383530bca01c41ad8d0480e301c41b38abf024d0d4e093807107a613a41a943d386920d1c1a28c4486a72f7c1a98a4f17ce148c1c5913503121e14354407186ce049c472807100ae13b4275876315e10d9e093835b024e015c1b385e508390d9e27688e509d60d9c433812700e22bc45ef83e103060f4c02b841d2bde113c34386dc87a7239427584ed06ce219c093805707a634141ed85e517bd0f4e1ad812686cf049c1b3835b19cd0d9e093805709d20d9c0c483d707aa57844a74367824e0d9c34b867286cf049c1b3834700ae13a41e9835b07c256a424e8a7a87a71794251817b02fe1ed4af0412791ca01c402b84ed09de13ac580885f15d216fc0938b0d0c1218e45ef93430716148c56284eb09de239442f807115d2015c0938b0d0c1213b458085bf0c722f7c9a1838b0a4613a40be818907aa128c626844f06e5049e47284ef09d61fcc58486470b7e01c457484ed1602015c1fa88ed011e0f4c66f844f024d0f4e472807109d613bc57485bf0fe62b9c58485850b52191c42f84ed1602015c274838b07a6164459495e10a452b9e27584ef16120fd4476808f0b0a191c2768b0100ae539c1f0838b0d2e164436e8d2f089e131460589668b5313ac27785a907ea23b41ae8b968fe716fc03888e509d613bc574885f09da2c043f98967261a047c53d80ed159e0c2c0ac4acf8b4205d4562c35d07c129ee5f38523071612923f9c0570b7e239427584ef09da2c043f98285098a32622dfc07111ca13ac2778ae909da2c0402b84cf09a22c344b385bf0fe70b8417482e7154229ec094864505b609b419945bf80ae239403884eb09de)) (q (ReplayFast.packedGroup 6 0x83c1d8839d076a3a547428e9b0cce0c4a574c6290b76074c102820f15b22b7c573cf73076a38f256fd163223a49848a9923295b309cc74d83b521a92b568eb933a95a7199c2c84acf8b4253b2562c08d04612afe0478bd0957b065c25784fe8b7b0f9c2de4a7d87ea4d7a0dfc5dd037d29ee310945a94df0d6c5cb4a5783ea4582008c01107820eec81845a98b5248ca52ac44b1429294610b898a948b0e642fe94168f5315d424b83988bfb505493083948aff125cadc4359839e1d7c01f9136802329141dd83c314a100362338533067a189421685db14aa004400683590eca1b443b087c10f621ea42bf85fc94a340ec92c8ede948b0eec522903706da293e0838db6948b495c21383bb148a11245278a512072031452ac5db0a6614ac2338625080a1df43bd86d30f9e506a528c107207a0dc46db4a4fa4ae291422983bb207d29161dd83c32075100e0198467170a100a50ac5e5092a108a37dc0f30df65082506c19300de47624f9c11305ce04f20a0c4b5028126f64de889f048e26ea4dec243048a23524b2c2171925124e27b92f282c70e0431981171a6a124c3c981630ee20f3a4adc46319021182091c12308221282236c46d06d125567c68fb9059a3f22057c2f3184502a60548163015d254e1f89170929f05ec16d48f18d66045425a8a7c91db021495748e5833e091c04292671779236e30d8259055d124e27f93170925235e1d3912e8feb1b2419947f38c7e52123f2c3f31cf11f7e18395f68fbb1abca9847b58d924aea3c2c2c70661093e2ee82cd049d1d8eabf95848e2b1c5474e8e7f07663a42396c0c72bf11c7e71b8e3b073a38e238ac715076a0f0487f4715a1ae0eec863470f8e1e0ed41e090fa8e1f434c1dd90c28e0b15bc1cc42b3846a0aca36ec6dd1cc239941ce8e628dbb1b7482b83a320a91b761da950a87bf01e40d4932107bd16fe29685290a5e44121efc0790352451434683df28f24e8c01e930129fe00821efc1a9228a1a3c60384d7264e49b42df92570db60dcc99383130b220f7c28b8c868db756942c84687857e2ada2dfd25b0d0e06a403c85be8d0f1a1c1b680791ce51a1e0d491450d1e301c26b932724b62e5c03c868707262852343d5a509351a06a0a82128cfb396480183a3201919a6243848115dd146e28d85608caf147c2c845bfa9ea4c841ca45a9a29a4472274cc6122c646021ecc257054d0f5e980815484970f641258b5f18b22dfc61785a907ae305418f83230416322c166897e87b3092c5af8c5916fe30bc2d483d7182a0f64663812d0d360c7c349832303a631bc1058c8b04fe0b34666866f0c9a27ea125c5a907b230bc096806d0426092c0e9827718dd092e2d48c1507b2331c61783d719261c5436d806d025a092c59e8b2b00624faa125c5a9182a0f646638c2f07ae324c3878705025a5034653871f06de33042db84e9049516a6191831f27d232b41ec8cc704060ebc5bf43d987b20b84617817702fe0c8c18e8205041e30541eb8b7f0b5231641388bbf02aa04c4491832704d231ba2d4cb7f05c204b418f817702fe0c8419182cd13e60a3c637827d177e0554098892089d3028465943d9841a322a1ebc12d042e30521c8c34b10420ed41d88e9686cf520c21f842f21950c3e8f3866e85670acc0dd8f4685eb549c70d81351c9506fe29a828f03b615643d88703017e06fc006825085a7343c1698d1327be2e641dd8d3085a733e41698d310742343a169c20f1a1e0e8c5cc41eb87e257d20b6c11f035213340ac416b82e6461a0b2c1a500f2056a09dd21f0ba901c6add91de80af05ac02b807102760594282850302e20e440b4c5e5089e18420b2c07102d604ec26492568277015c0388a3b03d501c60b591ad00e2015c2fa868109e213b40b481650cfa13bc0b68ac9151607ac1b38ad9061e142456b82f500ae4fd4169813a85eb12a48d68a8b0bea4df4225914d12a60bd427442d380e20e4c8d1856f05a50d9e03880570cce04ec8d182d2861f06a44a981ad11b612a4174806f024d07ae278807109da05ac8d68a8b00ae17d434081650cfa140c6038501035a254c36386c311b62b5c56a8ad9048e0b0c1748367065d05b60b5925b00e2015c27884ef03d614640b68173061e482c4a8430fa41605ac28291ad00e2015c2fa868109e205a40b2867d09de2a2456882e9061e2af4264850118821b1c161878515990d9e1b3943c83d705ac92d8505235a01c402b868109e205a40b2867d09de07ac2f185e507b22a244a885a909920f5a1ecc0570bc205ac47883d88b532b4455e85f5061d0f6602b85e10bca178c28e816b0a0a01c4239817b02e61424253918d27ea0b4a0f5c05702d60f641a4816d02e214143b184c903d61b72282c6c3099614021ecc16d02e209ec3da839189461a2c280427b8996451a0b6d1450a06198c3da416b89e213ac038805702da13bc565850506c205ac4aa836319a6183427584f110a613bc56584ed15a610248a68a510a9a17d4340867d15ba4e843ee87df0e5a1f54a10824d1a66214c5f384a70946481c25484cf05be2b7c53782e70cad05ae28284ef09d613c40388acb06c6214c2768ad31a6613c4275807102d62b042768ad310a613bc565850506c22f9c1b1816d12aa015c13d85e5082e148c0108391094a03bc9f789bc84f7015c03884f109da) (q (ReplayFast.packedGroup 6 0x814576820f041a0db41b7846b03ae2e4c5cc89330b1e2b3c2ea868b0d8e2d6413e827f04d224bc16c8b2d0b5e2e0423184610e3e2e6e24a84e2965b075c5cd8b2d076a18947bb4b9baa7a3da41da8e3496b307841b6836f15d32ba4ab34933807a08341028aed08d62e4c5cc85bb1266092457bca35046a2ada499c20f007a0db4106820515da11ac0eb8b9317322cac652949704fa09fc134892f16b20b5ca268b9b1e8a3a947b48f511c6e2bdc09882cd12652e6e0eb83b51c2e3904718802d247d2e662dd91ad00a64c149d94b93807a0814576846b03ae083c1b68b930ade1c7e38f83b507463dba5c9c20f040a00f45c58415a92e329420a4b8b807a014a576c345045a49841158a570d3a53b4578923095cf430c7468f7f21463ec40e9907504fa09fc1348f2f21fa40f40989365266a1e52235c46b06da0dbc1078aed03a62b9a576caed20b92e16ad189ff04722a625c0ca1d046a2a6a5bfcb7f046e08d44644b7f93fe0904453446b841a083c13e892f04d20db401e834500a6525c5ac846b04722dfc98291b903564ecc3469315294e02ea5bfc2c911b64edc53d95f1144111ae13f827d08d6118c5bbca1916b7122450e4b59a35a49bc164868d055d11ae1078ca5292e09a413f827d040a0d145ac846b00424efc035856f082a2d6c2c78b7189ce138c270c49508c111ae06d8b7116b611ac5788417081a16342704b718b1e2d869c684e696b7513457b847f14012d66107820d068a4c149c091b903560c4c34580bb277e2d56a7184e28b5f083c2d74b4d87d22a32596c62503ae390252bc51d14ad16be124803d068a0b249ee85af0a2e14742c5858d0ad615b48da86cd0d520a8c3108a57144116be16494b10b5e09a41b7803d167a2b3c2ea868d165a458c157949700a52cb601e8b3d159e2cb40294b458c1a256a596c03d068a525c65292252676152407595ed01b516be16494b10b222cf45108b2d0b5e2cfe102927c967b0d141b0946a965b2cb412294c3119d2cb69b68ab096571fb45968b2a95d32ba40eb8f5f076a38ca596c237046a2342595c8af04822812580c3e913850f7e18091dc849300f40298b0107be00f41248075016202cc10582030d0a2cb4236c48928990926124846d06da5622124cb0107be11b4124820f16552cb61a2927d045650c456f4b2b86da2cac2b786dc96573294a4b803d040a10549d94b0187be0dbc01e85d115b22c04029820f040a525c652858b082a52dc2408489154208d4a804b29811e02241cb4415868a0d841ad85230c322bc423993bf0042105458dd3db00d52bc61a2836101f62bc2587c43d21112c0601e83450b462c0400d933a96030dbc2d185d50d1a174401e8345274e4474102822c95e311cc20c852295df12244c44ae995d241d2569c489113128f636085d487bf00f41ef932700a50f7e2438a3d08da2b4c1ef84a90a0600f4059805287bf28f42368ad307be301c281907301660e7403d806320d10f7e1248a3d08da2b4c8d6803d15de2c045878a990902066c575805324de0f7c3498af0961f00f4225805306de00f41a2926f0d1a01d49d3911d041e2c349cd938e961b2c1c1d990751617075c7af4b07a10e075c7b24b01849228f42368ad309e60db41b7803d068a30145808053016202cc95a80eb2bd52c061b78c0515de46b401e8a990902066c5758af107be014a578c35b15862bf48d68a9900da13cc01e83450096257c27293e5193634cc3a688e70dee02c4059926f13e606343458a7503ee4482577c03d0d8649bc0294ad386da0dbc36e95890ade557457783b520e641d43128ad320f12bbe7348e670c4a2b4c7364ad985fe1fd2236c62b08d9297610a916288db0dbc2368629147a0db413990fd15b20ecc107939488db28f41b7846d207a0ecc1da9041041e396a236c36f08da18a452e81091e120a147a04a5d8c520a2414190b288db0dbc12482e1064e11b452e81d30aa218a47c44a5d807a014c1b78685136e29742e8820f292d29763f78551054d11b6144846c8a8b1a3434e85d488db0c9c170824906de00f4145855108da04242a28ea8947b09241b6836f007a28f482e862921aa09cc1429033212615441938f7308da15160e9828f0a8a264a51ec36d0c56189483082730aa228f2007c2cd001e07ba51ec36d0c56189483082492ace0db41b7803d068a0a241428eeb147a411452e8203040a39842e88131123529768228f5b20423e6c10b82cd14ba0b5c390915c94bb269c8ba897e947b0db4822902106de00f41a29301125e080c16b8f9b059a083c2e889a6925f00f41a293012496014a2a2d5f706660cc48ee868b0d9205c449782db147a0b9c52e446d868a0a9c1548183223e1a742a285e108da148c1c7c38f226915461a28549223a458c56f81f303ea447ca21852284930db41b782490aa2430c31590568aa309241b78aef0aa216dc312862b20ee41e41448273050a53e4811904b087e00b4061834d09021d4c3ae877b0dda4f640729071026a1794839844b27dd2bbe124836f20ea18a487e828902123cba124c5b90b760dbc124911b272a0a240848f3e849316ec1b6836f049241742dd8aed841e2ba61da8e68849316ec1b6836f0c52083c56c836f06da2ba431485bb0b6208141078adf041a2bb47d18f731cf6424c819821701420c9c124936495db) (ReplayFast.packedGroup 6 0xbcc9d2438f81260e3a391c7230b764c0a391d0c30b72434a38fd44513d9002e38f800b06de17442a8c03d068a09244f6846b22c644742a8825704b22b5238fc00b17164eb41b7800b0e461c7c7b1810925e20a0c1388557064e26e42a8846a8e470dbc0058f6305120424978471f9ec618ac9ca86290b7243f238ad5bf0e2a091412188d28e2b240c1208ab6801700f400580528453239c11489ce8b5f4d248a0422984822a620f6c245048e26ba005c1ed001615248a185af0452106e13b82128453002c11481ed223a0a8c01e834503ea4cec20d870f95e248ca20dc1ed007a002c11483452676469c2a491430b5e32940fa913b0e1e148c20d87c88e1f09f406d45af807a15248da808d06460d1405994cb031a008406b85a904064982248c919091224721fdd14d07f6066c24393e1139e1d3423193330e8612a424889e08aaf443ca75400b83da023401e800b046244e434e85a715e253b20f6c27f06de17441b6803d068a458c235800b003609f4134827700a6155c2d782c9223e4edc15781ed06d11c0e4ec8987047a26c22d7ca7b0591155e18e91ad03560cdc34686910aae1566a2a95008aaf0db407d847315e2034c05882130a5315e47394391931a08fc44e41ed8d1a1a54337869d24de023c28891b9226a51345b88463090a561a0ded059085a4182032cf1b08723c5202ac43f087a3d0a005c06500aa0ecc2d78391001618ac3128f5f04fe3e0a005c3910b5e01942db8345007a008402a852908d614d42ab87b103da1c34381800b0c4a10fc0de8eb905123ed20dec36d037a2b9a1c8c5af00ca16dc23580550a5215740f687b10e061c341a2803d00420db4215843f07221564030870f00160a2475c470f85123a9a2acce730782208452a8e88872301542d780650b6e11ac294855d03da10f43d887030e1a0db47c1800b1f6a06f438a41ed8f721d6c3d8870300ca0d1401e80210b5e0154294846b07820d341d381ed22e63a048998069042e39120f6c345007a00845f080611ef63ea410b913280cb0d1401e80210b5e0154294846b06de01947c085350e1e1c7c2ac87b10f721c343ad81ed07211c7e31586251ec609fc87f470f8b5e01947c0853500aa14a423585570f721d6c38783918a523a3c01583a9069a43941c88427085610f48798a1521fd1c3e2d7846b00ca3e0429a80550a52155c3d8870d068a00f401081ed97c201848728b631f6501961a2803d00aa01941da8e3f17c20e747be40658b5e16ec1a2803d004201541b785d108d60db41da806517c2018496785bb073a29447d540659ce601a40328e470456294202ac36d007a0d1402a81ed1f4a06f4573802083db0db402a8f75042e16bc86285bb06de1744235803d068a0084387898a837b00f41a28ba68017085c2b381bd001607b202ac5af08d616dc292871f0a6a155c3d8870d06da00f41a2802100aa24cc5f08061225a25941d08acf0e45259685a8b631f4124ce2db85250a6a155c3d8870d126639d44b28ae71f4124ce02a893315cf01a473949338b6e149429a85570f621c3449983bb1c862b3e10b81ec9267159c1dd8e428e3f0db401e83451ee20e847b78be10e3d1c8e01e834517c200840308f9e8e3f0eec71b45af807a0d14010870f068a00f4010836d0e3e0dbc2d78345007a1744235942d00a64efc95a80bb035606b4a26848913191c7e03480611ce51c3e91881f3045516be38f8345007a00841b785d108d60db439189330e1e16bc746493380c24b3c031898b197e24be1d989328e47174487d8f871136028474c8061259e29447db471f868a00f41b7836d0e3e4ad43878e988e3f0d1401e802106de1744235836d256a39cc0349251131632fc2d7c70f076639ea235c46b06da0dbc2d78acf15ce1c7c8698f8703a62c1c13e827f04ee09a479f9105216241040168c248e3f0db4235836f159e1c7c391892f076643f413f9074925f074c084892e8e470dbc1b6846b0b5e2b3c38f8ae70e462c340e983b31efd1c8e13e827704d20ecc8518f2f207a193401685dd17491c7e573871f1ee6074c82e827d04ee09a478b90932066193439182cd1f461c3c1018e7a95cf2b9c296852b0e3d2b9e8698f870b7e074c13f8b06959f11ac1b681d7159e14942948f74959f11ac0eb8acf03c20dbc1b68ae70e3e2ba458783b31f052c3e23581e106de0db45678ae70e3e09fc5864ae99eca09fc7c54ae78c4a075c0f08ae71eea3d9413e82691d56491c7aa4ae783ae07845738b0d076609f47b58ea70c9a48f2573c1d72ace3dc47b4827d04d20eec3268ea51ea238dc39182cd04063d12567c1e108d60db41b78277161a559a499c3a1217116be2d7843d0b5e24cc7b9922704fa559a499c1d303ae417413e84411e2d16be2d7871f8e3e074c0eb905d04fe435238fcf731eee09fcab345af8b5e10fc49781e10e3e3d9c13e8eac8e3f0a2413f8ea08b5f074c0eb893288d70db41b7846b0b5e083c38f81d303ae24cc82e827d04fe3c5c22090d4926724cc21e8acf04fe10fc77b4acf887e3d02499c27d05122c3a38fc71f1ee610fc21e892f9d520a247c4471f83c22ba413e827f244e39041da8f768b5f0814106820f15ce07840eb8f711ebe09f421f8ea688d70db41b78205041a083c2358ae703c2075c7b88f5f1c7600ac13f82691f0648fc7a9446b807a)))) (q (q (ReplayFast.packedGroup 6 0x163c14088410ffb136c241c60f0ce90a061a3810b10a24a5442284832c020a044234483909e042c42884d90906211a3c2c3f707da21241b3c739107d0a061a38739276a20fa085c10b108e058e244884e8217042c0b188131732211432382811092195c2c2836710921abc00c882506860d141a38e7329ce01b440288011cf90d9e32b8849068e52cc41f428182c64cb4409410b82c6204c0d4850902c6204c3c284d70c8e212432b85851082058c4098343068e0d241b3910302a20a0408591128f0b058c4098b99108a12c40d48647068a0d1c28392c90d1e212432b83db0b0a437441f90f7079a43aa37ac0f10f09058e32381630cae1ff437a932710091bd61a483470ffa191c0b186570e7220fc40e8cdb106e00644128087098a064c03783e917b21bd437180ab046e207a3fec64702c6195c1a2834717422cfa0b1c34502c61ff459f886b198a212259fc847032e1ac42628019104a0d1c1a4883f297613fc3ce879f0eda465c3ea8f7925de211466d883713e60ebc5e047fd82c6211c0cb86b1098a04ac323801d06860d1c1a4880500f60fcc3fe84ff09c61e7c66d919717b220da435c019104a0d141a3886a82c700644128345068e0d240b182e7106e336c40e883f0e722124435d15729ce201240ec845098a00644128381234a1e4c3b88f7907d20f9c40293271091058e095801d06860d1c0b188491ce64c9c03d4739868a0d1c5d04163803220941a2834722ae20140b194e7107d058e00c88250b321abc2628347069213c4945884519b621ac41b4019974e2efc6178163270620fc409885109e21ce442485970d5e006440e8837098a21ae3ee87eb27a22f5c427481d8032058c5df8c2f2706214439c8849174e20fc40983470692336c945884480332efc617816327062144409808d05c20b9c41b92ab03e208ac34b82d904aa006239ccc2f177e058c9c18813265e211c93d81e910a2207439c9265106d20765df9383265e2e9ca5d44ad895a21ac40e4163977e4e0c0b18bbf17f22cfa0b1cbbf263e058a620c4cb17d9058e4238ba7107e0f94617881309762efc62088370226065c1a18347261239cc424806d0b2e1aec0f581630f3e21148cb8bed099e4c644204c4197f24aaa617d2a1177d309635a808507de165c122855324b9306e15181ce982b122442a4c0b8d3a08b23c2c345069211c2180c1a706021e12602c343069203b422e4309834e0c248f54c03874e4382435c86b10e12fde345833690d712bc4354bed868e0d24a0f481790ce20ec17392a4895b12b425a84bd10cd12b640c84ad102d2f860f8821297bb4a4c97e87a4979320141f48bc897b301bc4f94bd7868a0d2430b8615105632744214bd588e2210a5e4c805003a0d1c9368c51102601ec422806f2a6d2e662668b98978b1b940544bc185ce4f3a5dfd1fd2a9d2ef60378a2c974f16b41a2834701320f8a5d2c17b02e605625d0c5a107b52e6608f934a96c70d0c1a387fc95df122442d4aed8132442a569c1a706020562541c3f10b0a49a24ecc2ff058e1fd24ebd11d2691262e162897a92cb091c4da470f8cca197c35447039316227a1fdc3fb13cd15ae17293ce8aa30f041d48cfe88d712f40cb9222882b12e425b89d287f7226411f8988849315ac2b686a880171c3c23589d70492002c136d1ad0e3d002e005870f08d62e2c12489d713da0db401e8345136e0b0c24089d909ee1054164832112ca29ec9df826b04da01cc1fd441593ae09242a8400b8e1e11ac5c5824913ae27b4381800b06da00f49c089b7058612044ec835b0b1a2e0420a82c922821b724ebc00b0b1e2e2c993870f0e06525c235800b13ae2a0c1a28559090e0d845b189cc9507275c5c593270e1e1c0ca4b846b00160d142ac8a5106c22d8a4ebcb8b264e1c3c912846b06a227a44f8898d033a1ac425c89d7138e0d6c2ac49d7810e166ca2f498b931e08ec4dd4703841e002a124c70f001609245c5870324fe08248e1470384922e2c0d591ad0e1e11ac01e83450e060cdc346898b13d22b4c95a80751506120489089d695a727a41a2949701764efc541c48113ae11cc2068a82931709245c581ab0e0646fc18e870f08d6002c1a88345091227c44c68599033a083c652949701762fdc03e89c707d6306c25484bd016e2472381c2ff049111b6569823f15dd09263878249001600f41028aec849316c4387846b007a0d14ae3940304921204381898b277e4ad405d81ad08d90926387846b28060b241244b9387ea0f9c4484b8186c22dc6310947696c75204af84b59937226a417289f0965b120444a4b0f8c164fd2586c90504822ae21fdc9ef136e0fec48d470f807a1c3c0294b0784862322574d1d70a4615c489b4a6986160572528c48314d11c3e01e800b068a458c56a8a510e1e008499d81f30b5a10549194ae78d1617ca387c00b22c62cfc8b1800b15aa1a742d6870e94a344748b1803d068a4ad407c8a5080e74c040d2818d017601cc88f4ad58ad615c493e4acf93d22a0e24389cc94d312244e84a558912252a528c03d0a9246d400d808d064602cc5d880d3148a25e689d85a8927329a44bc893905d22a0a4bcc2e312f128560a88c068f934d24a6887c8931729ec06c914c92cb27b4240825714f62762499c1750d1e44da410c3a720cd1f268a0822c8f73121458447b1a7d2) (ReplayFast.packedGroup 6 0x4322214c439086e10a486642f585ea48ba32cc4bd0cb11b2e59595c6845308a40f6c1ed160e224a2e2c6bd0b8919e634b86708c7718ec17d920c8caf445c73345218d2a19c228dd1dd0d0a01ea256cbf90ba5127e278801e86932fc484f9095074a42b21a3c2c3068b066cae743439e6610c4788433597f22b1217ec77b0f9e55e2143c6c9242d09d63b9874307ce0e04ac5928c83ff149c5ce413d97521f3a07bc2d705b205c43458334803f166c3d7401daa321e7a00cc3430692006400e801f027a2bba00fc485003b0d141a4801d08e205cc00c94790d1a141c1a1886f090e195c22d801f0c1e21c200fc01906920d0c00e834508e205cca3c868d0a0e21bc243865708b6117413a80dd0bea0d1c34a849f02f6191c3568c05095a2064143819105b6205a00ec01901ee007400f8c050f1d007e00c83430692007c09ec45b0512117200fc0f7003a205400c801f06860d2442b80ef01c23cd478a84291e2503de23f8520803b00740ff4019803a006407b847f03fd007637d8343068a1d9a00cc01d068a00641a1837500f247f200ed4790d2a0d1c1a4834508e205ec253801d09c651e434e868d068a0d0c1b993250a35007600c94790d1a007433c40f7827a03dc3658307027a03dc36586c505fa006400e91b900f51b2e17e86cb027a03dc00c806d0ede1e9404d86f510be21943588815032e12a41a3834909c6161466d92a710711e9617e950500311dbe09e82ff01ed1b2e17e813d01ee006400e86cb0cf349bc03d42fd85fa217c290c48910c504f643184870912215c42f84d509ae04f443242fd89ae1e3a0dec1bd087a10ac83f42818bbe0bf200cc01909120a0400c847f10c5147e1d792c288f30afc121955e850351e434a834706920d14238817b094e006424488690d3a060c1f18c1508f2327434681730502147c27d8343270e206c1c084e30c1e118413e8271066a412416d883c8a3f00642428aee88f300641a18349050a0a0c9088f3915dd006623c851f0032217c0ffc48110dd006623c851f09520d0c1a28347069251e423880190d1a1a5434e817b02e6060c43782bd094e0f8c43388530a420e0443884db103219e4126860f23da118441d828304fa412419a81fe8a43191c23c851f068a51e41a3834908e21a540bd84a70ffe138a28fc4d50ede0d241a1880308c209f429091cd101203dc26b851f068a0d1c3d248098a3e0d0c1a2834706922022401c5210ede135428f8343068a0d1c1a4827f239a200c404c86510ea3274a5691130df61642401c521239a03dc3b784d509ae147c1a18345068e0d243d2c13d193a53ec88987a50b2104f640a813d10c514861a18349050a0a0c230447990061dbc1a2834908f2202442b4479890e218c23c86fb0a412026a3c880588e21a34a02480390b2121c43748018d6657423b7c4810edd1bee1a183450df51dbe1a1834508f6216c26a876f0df74c9c37d476f86860d1c3b7478587d6165c938465795de2162290c6570a420d0c1a48427090e184443a878510e51ffe0b9817b06164e1a3d2c3450692527c238413d85d2065435c84a909120b0c42f93e509921d343a3885d0dee1d0c3ea8115027a46941d793608f1f215c24388628f0b1614881476f8cae39ca3b3c51b06e51ce61fa8a0c88d30c54234874d1a0d1c460378bd28df747f41ba46f590c24c1440446b78702469200cc345069211c40b994790d1a32744198487091220b4417850924de057c26a88311006204441a92bd22ae0064411428185620a0233cc345069211c40c1834728f21a741f1817b0d2a129c64e8489103220bc43388530322045418c942109da1bec3998085010e1d0c40588271a6a4aac41d4479868a0d242388183068e51e434e83e302f61a54253868d003e121c242886910aa21bc936926f01de206c40780e100de0e04712438983021aa21b3c52f0bba1cb439587d9280d0bf6063805b859a094c388805a8027004c3b3838885030cd4a7d41ff85c603da0b2cbf924f9058e12a82a9054e1a544a7410b8d2a19ba07bc0f702160d141a394e682170594422810b10a20a040bd8bed099e21040b18847068a0d2423c8bd482cb058ca5d883f108e03dc08588510032209425583811ef2518c3b7876d106e1e3c3ce836710260bf408e816509b607fc42043678f4a19e455e41ff86860d1c85a83490856437a0b1c0f702164c7c42840f78216214407b884702c60074936807a81ef042c42880f717da21140b1806d003207fc4248825100a12ac5e940f782c601b40ff8849100a006441284a901ee2f4c4234163900a042c4288163108e1adc37a84d906cd1bd600c81ff10020d0c1a392e28d6f042c4288163108e3104422801903fe20041a383490d6e393c2478e528d6f058c42380f7003207fc4008e5481ef042c4288c41108a13b400c81ff10022124412880501060c6c25484d909aa204c42083f50326045405586fd0dbe1b8437a919d0f1a465c42191c7027a1ffc07b81e905c220dcaca882a86cf01bc40941ff83fe0d9a140c347069233aa0ffc8050e72211c3c281a1103a12a41408019104a07fc4228f790eda1e7427f86b7109d07fe08588510b1e006400e851f06860d1c1a48cdb099e07fc42082130cd60a0c79c47398216214439c8bc9107d2076140810b10a2163c5b142818216214400e807b0622)) (q (ReplayFast.packedGroup 6 0x1a4434f828504e62d0a011c5db07fd00065a580010302008c0838b4080471a641078b4b0302008c27c84f527b600041d48107168d1a6613b827f0d321a44337805905a613cc27a84dd09c6060413e84f709ea2d3ca17827308c12d3e0c0818716961a4427b869f09f20de491982af188e0b220c0c18702f209f45a5805905a61a8c34c869109e6060434f84f504fe09dc1348b4f0cde2d4c10192571a2615ec22484e30be6036c907852300420d941bd4b5382f2016416984f3030213d45e34b4f84d209dc13f827d00b20b4c34c818b030e1a44279817903021a7c27a84f927b6083c92b8205066e0554224806b0592138c2f980db055e21840e38020969709f402c82d30d32062c0c384f302f2060434f84f509f209fc13b826916962d3c9ed820f24ae08140aa844900d6138c2f980db17aa21825a7c6a3030e1a440bc869f066e174c164921b055d2d2e13b817904d21a4419b818709ee1a7c27c82c9055e48cc1ba404f83c6013a59ac4f709ea2cd4a178b4e963b016451d82d29613082c1454ad389ee13e43f348f78ef62e1a36cc1d50db11f9e29e8368870b119c1c293e327b1123e5a99418870b119c8af4157820e042459c413381da2b4a02cc15702663274099805902ae300427984f709f20dac1b88cd5168e33c427e81071796581467a846715960f9c584413382ae325a02cc15702660e7c1d28cb7191a055c09983ad073e2d5c1c28059172233641b68b57169630f41048c1d042e1f9c47b438582ae04cc1cf833f16ae2d4c27a84f924ae109c2478d1b0a4e189458e8d0b2876000463181b70bba34ec3e7870107060e1456b4b1d89ee13d458e448f96fa0004a248d0b091e03142338d3f22bd2c762478b1c82af4f7c6434133993a30040c5869109e605e409985170a3a322c67883b9171a13f41088337186e2ba4a26413396ae04cc67885bb186d04ce60084a90d321a4427984f702662d1c1b68c8b19e233541dc84fd24ae16445c68b090422119c338844f19e904ce600800116e6322c02584a9031605e40c0820f186e2e3405a8157013a04cc4414c93841e2e32600cc9909f213d464983931936300264eccb1076233c264dc6a30d22083c2e94c0198022e3264cc4f909ea324c1c98c9799160eb41cf820f1721324e28b851d15de323262ec5db0bba32eca1d8c5c991b321c645cc8b076e0eac6784c8b9a060e7c68b4c8789ea13e48d18c8717460ee468b4c87876e0f0c5c84c85811e4a6c1f046358846179431a867098fb12e45254c7b899649ca5adc4fb2a7d2b3e25c916c941b1b042c78a0d0ba512162428b5a94a32b3c5288c71890a2742637c31d0d9217a2634c23b0482262262fd16318c10ace5098a91138e0acc5294c5ba19e316623f944e93e71774295864d0ace18143e7870d017e003a39bc73713e53146359914e8abb16642ae4c4587863fd2620c3f3097249e253ec6af0b0a29f261dc5852aad2f660c984c517b11c4625d8710985f10242384c1580de3942602c41101d211725edcbdb17d23392020c04500812ffe35d928497f701bc8c24bf782521914179949097e312e40f543038d8a183c181867097db025c0104be7861a120a5efc1f90a452f7603b885a97af0fdc0d09218809f00cc051804f27f92f5629f853d00920082112c59b044909d6258859704e92a0e357858526c11ec6264850702e64d9a2aec4b91505156e188815c8a171574285855a8a831504ae2401980321ec2039c01900e52ba600c8ae8979b00649a64bc98032337252bc01914ad0c3e00c830e977f00645f34a9f80322a7a1fcc01907f12ea600c922c974f006469943d780320f5a09dc01902752e6600c95c0971f00649804b63803256ea5a4c0192bb92cfe00c92b8960f0064ad84aef803257c255ec0192ae1283600c9514929f00645ef48f180322ffa05bc019016d239600c93ca90eb006499d487380324efa438c019274d21be00c91d690d700649bb486980324ad2433c019246d219600c921e90c700648b048618032479a33bc0190ced217e00c919290bb006488f485b80324482010c0190041148e00c852290b3329403548578186177437f43898d2e17520bfc17f071120461db8810886f10e421b46b789621ada2b5c6b30ad5215617d92dc90a70fbc472485185d223c2427c1d923b519b631c866c90931fb4ae143d981f20f62423c6bf29c90bde17b9594871f16941c7405780ae2f32422c0571875210e02b8cb49083015c5a4483f80ae344241ec0571a1920ee02b8bfa9073015c63d483780ae2e3a41ac0571a2920ce02b8cee9063015c684482f80ae3462416c05719ad20ae00c9230904f13ecaa0482586324b6a38bd56d172d06d60da87169047186c8b7481f823253fa40ed26123511cce047913485331b0c96f421d80ae325a08bc61701e60c6c276811702de4b6c399821d0531206e3468500903314242714817884e108a40ac235032a4b1a409c1a725fd20461d583c31d01203e04295d090170afcae9480987022f72401c4a925911ffe1f884bb24f105ae15482a70d1a05aa087c199009a043a3d7c2d702e22fdc16c47a58f4a10ac2178eea8f4b3bcc21f90588f1f064425e810929111dbe00c954880e3006403847678b5a53422e2c5970b891bee0a887788deb00cc29b81d51865177e6b48dc10bbe382221bc43d085a) (q (ReplayFast.packedGroup 6 0x187464b4d0baaba41cc1da8e669a13271c24089be9a0b168cac04d039bc637546b192471b5d3406ad082ac99ff0324069846099f70e847424cf990ba0b225c6c1dd171933de4e382c3135933d657f848915f133ce16282bf129533c61b1802099df0c842918c870b9a526a676c7e32ac133ae3108101055a09a453d4ce78976292a672c26f04ee0aaa671c6c10cdd2c5e7f68b791d8d29fe58b8add14fe518c51844ad8d8212b2670cad3076a0e747274cdf821204346af4cdd858a0af44454cdb990e0aaa66ccc87055d335e2bd852299ab15645288cd3881a11c22f7cc7715e217ba668d52509c533362f58560999701449564cc9a96e28c2515d3b5091228aa663c9a50c6227aa23bc47717b5330e15487ee9983018c1f14cbfa62a10349d94a65822a299265ec6030bd2118265dc53d2bdd32e6a4c8472996f03ac0104cb5a72650949ec4cb38d2a15ec64343898d160e22658c7b3039132be36682d2995b321c1694cab807e073a5e5c015179532a61568267055d329e5aa8020993f0c8c1698231190e151c0e74c9d856a222a64dc2b5133d32660058372954f2a9c55a4493892618742914aa788fe2a9a64bc3610a95291e52382bd15651756467848911a50b7e36385d484c7098c16f86430a45324e08681091ad9323e1ad8bda991b2efca5244338866111c7494c8b81a647a2644ce231c5e10c4714443b887e110421d90d0990f187c30d852298ff0fc41f988de83fb07f42914c7589122bd2639c25f05152f8e0868be298ab31543158629216531bea1c80e498c70cc4199817525c931760838dd098ab414c312904e989b1a342a541bf8c4e06fa61ed291249530de8a08e729837306c7374c2b8c4a001260ec2c70fea486a583c6c1160e19ba60dc0a1013a37625a4c17d02ea2d240aa4c018a8e306a5f1c1091ac52f3eaa98dc29797005c5cc4bc782fa2f0e0ba81588eab05340a3818c8a17448c312850b0ea92ee646d82c89747122451740bb835602ea5c8c29b18112e36018853527fd21ae43582dc9707192c3288fec96fb00dca294b7396ca0ab25b6c177031202ea5b2c68d0d3a174a5aec6970be621ba529ca91056a294a5abc6510c9e43fa5a9c8ad046a233a5a7cb4f1de6112477a4b4f88aa114483d4b4ba7824fa25a3c6c70ba52d0e42d84709683090c11c8a08930f08ec4c34b3b977e129259cc2370482280259ac0bb194a036c4394125824a2cce0908020965f1f44285c6d30a152c76281850102e64f22582d05702123c42569ce4d1fe20e8c7f7496ba31623deab49003073a3fd2436c0f901b51f3697a951089870fe49d141578986055a3d9c043007e06322d2c17d234244542d283e08f47149c89341bf8a4e06fa3cad3b701f21092387c52f249d1aa622387950f463242353c60d15d11a8e04c91bc8003000463740418002010234fc00126551506000854084930004124469980021c3a039c00100e51a4600095e48cef0004a6545e9800217a2301c0012bc117ae0008c4c8b9b00042f540d38002034a27cc00125d913de00091f089eb000489244f3800219da22bc00122a1032600080c885a70004354418d800206320abc6ad28cd049e0898631024d016611a82371195001629387b30c050006002800107660ed41ce80591926340a02cc00500020ed41d993df1a262e8a000c00102ae119c6858157000a01641698c8f19c250ec68d8c63179e1774240956a836711845ed400199b200040058c3c82af0014348815719e24f7c68981b31a2d0e1e01d929883670f045c8418b891225aa0bcc2e922d9055e27b84f507022c1427b84f509e64f9a002c00100b20b4c27b84f509f2115c0ab836d070e4f6c92b837108922d5c0bc8d1b19b233c4685862508ce00120bcc1b3031605e42e680ba8d2313cc27b84f90d3e2b2a0d9c15700020dc45ab84f309f250ac0d9862526f506ce02c82d302ae000492b844906da115c0d98cec8b9b083c1c3c15700020db422b837116ae0e1c68d8cd91a2e1734685800d8a4e00322e6c15700b25664169438782ae00041b8869108ae1a8c2e68b5709e613e41c385b51a861894247cb5b0f990e1e0ab800106e21a4435185cd09e613dc9d941b388ce34aa0abc69909e613dc27c90cf196e1a6422b815719a2317400084f309ea23dc3538cab0366512c01e8ad30a622d5c293862510da180c58b87cf0fa21c043698387091e32c42da93df199523de1e68cb127be344c66583bb17051a66000869906de32ac65b86a30d2213cc27b869f07d60f349d98cb127be174a34fc4f709f2316234cc45702ae334462e84f709f22d5c29386250c061f44369848f18b20fac65b445784fe2c74639805905a613cc27b8bdb08ae04245e14187a3de0dd20c0c4671729055e02c82d316ca055c6688be308563384695415796ca0164169843d085a2f0c6708cba80030604000818700b20b4c6708156830300040c0818709ee13cc2ac869916720164169869f18ea23dc22a8107177123de63f8c89084e31cc2308027192209c43a988f718a91a7e1a88b6d03aa30aa0c3c10d0d3e0004348818116ba18a427b84f30ab2061c0bc918716661fbc0e982ab165e09341378b351676119c1938aa48f671ecc3e8418183021a6627984f717b5060602c82d308ae00040c0815782ae2ee21ffc2c12a7906060008179030e) (ReplayFast.packedGroup 6 0x138c22d8bda86bb525c06a82112b5a2d9415792d9055614fc682929d1cda09fc29188750be610642098bda853b1efc2c440d581aa331410885a106ba17445b2829d0a96458c93081f30f1f011c43847378e6e396493a8e508e6f1cdc7f883c120191cde1dd83b51fe9152e156817319090a7614d829d1a0103562a5821104ae21a4439807510ba0d7413480d51ca62f5412a82590f6a01e4036824d2b5a2d9450682ad0372070402388650a46174c3558499041609cc3c78737126e318462d83e51fa241dc83c89210c9a2a9a3c7ce890f1e298239bc7b5049a08447e4904b29b21cdc1f28c6118b51e3ea6c8e890f1e0f9471f879d1d1d38fe8ce876d1d251e3e15f89f512461e3c50447379c7a2ad45338947098a1cdc6914a47948e3f4271ec2351c7e38f408989f69d27089497781e906fe15ea52cca5907620edc82f4b7388be495a06ac07510ba0c8406a8b729ceb0b0c4874e5386ba1742689c393072a145c52ac0150399152e134835d0422525c05c8b650ba20ab41c3803b24f607cc438436593a20b0c4d7435d86ba08442c58c8704ae09644348aef10ca071c2af83650a950ffe2e485cb0a7e33ba06ac0b3016200ec06a818c86bb0ffc662821104b20d7457743ff8422344c1ff858b190e0c842e485cb0b9a525c577853f05590ffe108825915de095412b820d1a261ed42c58c870b1e0934a4b80b900e204ec15694d90d5606e401d8549038621c44398271040a09cc42c837f1d2629547448a6107ca3a641ff8d4309fe1e743b692ef13ea2824173892294ab1ed4a6c858f042239d449b8e531cca3f44778892102622952729c7b50b1e24dc72980b89ceb412c6308e691ce93a6685181e11fc53a4e63085589d1f13fc15f8d4294c30afc549893f0f1e2982744c2bf058a2aca73cc9b5058627a273accc92ab20cac11a87451fb63f5c8ce862524be2b726afcfcf07463922697cddd1fce078c8554d1384220a6c14e858b168b321c68040d581aa21a259dc4a708922cea3abc7570b11296683b9057077a41ca523cfd907663f2a435cd0b13f60ee473044ad8bd211ca159ca59148d0846108858f095908461088d1304c7080c93d42119abe1ed43f7826304220acc34e8d1300ea21aa131cd1304220acc2e4820b0b421a9413142b39cea0aca537c3a720d10ace1598e8916ca344c03a821110d73a3ca4c84998ab229449d1847306c64dd2159cd5f0422344c03c875f1d123a4c10185d30d2601d453782638422157c5b28d1304061d7c03a80791abe1ed4131837106d64ca473c8499274621ac62d83e5126d098e108855f2b5a2d9468982030ebe01e46af87b5157e098c994886b126e0acc1f284999b923d7c0ea8fd08567122415942638abe080c03a80790f6a02cc058836f00a24e8c0108c5b17b60324069846108ba09cc5aa88190932098c49b83e51ebe3f447ce9023042e248416689f4957f414482583b3208929be2af87b5198a572c537931d06d60dbc0b880211cf221ac49b8abf17b603ac5a28d2f09c63a644b890729d3313f484183b320b52d165a285229d27082c6894e91a106416c1d990729d1f0dbc9d185589d13083c6894e8581aa0632740ca6f0ab139f609681d903a62cc259bc12d1852075459b4e799f92370c0ea8f589a27344c05c4e6d83ea49ea689cd5f0f6a1fbc1088e6d1a2639d66af87b50fdd344e2c58e7504222db42e494970b96357c1b78d13198a32941b887b50abe2bbc27c86030bd21734102807118b62fa473c904b1f3a41e4831902320e20b342338cb49cf30f9449b8e5f076a411273acd5f0f6a1fbc73a4c4b98960f045b54e75841a0844736cd5f1c8b0dc4ac442118ba239d47368e79042208241c48e4484231744108820907120b6416e80d51cf701444344e799cda17441028389194a547273ac2f31cdb39b42e84e6fa09e3f240f18dc29cdb083c7364c33806214d46194e6d8ba239b405c4d759aea563a736c20d040a01c493d93d31abe1ed43f78e6c924324ac4904e6da92e15143da8e6d135615647e4800b08e939b63da8b0b1cb624dc729d4970a8a394c1b68cc508ea39a61f28c589cb73d647e481d7209d2c2e83a8b0b1fa1394e1b9800b2af926ae4d58e5293f7342c82d492b846a0ba417189fa924308d449082e5125526aea7882e905c626aa729c91f2a86243a723c4c1098a2be271fce3f1c7a4f940ca84c52625391699482dc9c87096c16b4e4184ba0b62581c6310d662c0a71fc235146538f649282351231007e318801e9c771acca1e87e89c732efc2f94e3790b611ca66bc86519ad38d6254897102464e126fccdf91aa60e9c6ad4df987820ea46fc4e3185ce27d270bc91505d227726b4c60d15dd357e9d582c89a8712e425d894c9a832d8ca6e401d8d62007427f4d3f849a348a383c2170e0d124e24982d29a7b179406d4d378b46150a27ac695190e13d2033c067072934ce31c82d2803f044c00f4d3181ce0082194d19f065134be1c58abe9a5706e40e58c5f825a13da53dcc5f14f512865d384a09a4f05ec035885c9a4b12ac25d89169a2b12e468a4d2186422174010818d01aa0aba68ecba71279293652689ba9a370d746624997935e0ad44cb4d1993ba11fc4f54d1793be12cc48c4d15898a2462689c6911a2357bc2914d0fa27a4f5a669c0fb19a534369a38523192f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6434e92d89d5314642b04ea7847a0ad44be4995932a0ad44d64a43948626ea752c2e51349290e11e898e932f290c4cb4ea1935e274c17489129d3b08bc42c88709abf08146af4e9b8d9621bc74cd1b323ee2e643654e93840a3282748c243119d32866af86ca92c72fe4a8f4935926a258c172894090af3e3c7fc900f1f7e3b3c6508fe3067a215a62ccf4d1ff23efc1c29006974705dc0aa43eb87d63162509c391174615621c8ce6d072102b69d988ff269e02b437287cb0b864d7c5094e8fa8fe3f5c3128fda9cfb39f411c824511653a2611c8245114d39f64828237146d39e65d18e6d9cda08e412288b09cdb28d411b890297472e8c11c824526452e8e47e8237174539a647f824527650e461c889ec9cb7253c1f04e5390de08c2723ce4d00523b2263bd20b18ee2182383d047209e412c7ac8f991cb616ec3834e45a4fe49f4117944310dd390656a927d17f2164271fc2c313d938f69b48874924f55cc11a89269c6b55cc11c89229abf480c9284d43a4de2eb4346808910e108be9ea803b27a6023411741c38386148a69ed3bb07c1346e6438b3e9a0b1564528934710de3432670c85d054d336658b8fba84931b341248590998b458c2a4881c993f1734154426ba40609aa642c241046e280263dc2ff05912806503848114010ea67e78e4907523f2a62fc25505b109ae8d98053167e09ac96c46d982e60552018c0310db12166044885889eb1a3427a46a9805a1aa2541c4b1150530162688c04966f39f459b463f8c7e39025c5c56f165118ce3618c7a896b0fbc93b433f8372317a08bc633022d004e19f801288d312d4234477583221dd240ac2e91029127e18d849e9703090ca5a4ad38d6a49aa32cc6b10cb1299e5c08c6092430b9c9ae43fd858a0ff23d2c14d1241088e111820f0f4924860a3869e90af149c16688568f4b088c106801f0b16248455a92e902e246b497586c9063a46cc029931d072e00f4102920324a209fc13e82690b1e1e942a283890276299c9d185f306ba56642ac88ff159608dc515ccc914563162565c2f5159625cc4b3c48112cd2b2e4b88e6920111e962c585c90abe0dc426187a4956b0b246438a14954f0fa41f9845b26f5299e00f8a6197160dca3d2c7a515dd285616491b3240633e46804a0fa70a391c4ae49218446162c2c7801f236628541b6837100a6151401c8037263a00ec23a839722922cfc10682050fea1fbc3fa8389003e296450786c7252e04ec720892113564124a9d904a92432c2c72d892129fa0fa48cc4a0f8ab223fc5858237141d29666af8fd0942b2b6400f82230b1646cc102920300a6494498e803d072e0dcc36e85cb0b92157c449ccef0fdd20866708ad31ffa0ea472847a5997a2f6a348cd43097612e415f891e8bcf0b14469443ba2a6070ca3a4223941a088a20cc4190766208220cd06d073a41da111c5d104460dbc5b2801f00a600549d18419087647e450a8bda8877007c076807a88331744111827d05061fd41388b65003e014c96c87ef1c890ca62bc8d1d0031019621d806485b701dc010422386522d94ad6801f00a60054111826904ee4b6416486c924761f6c974859d02e201eca6a4223803e17445b2836f00a600549d1931d00720ca41c383710abe0ab4111820304161fd43f784190bce18442f2851d231a0b6cac145e78516108479c8211148d1066ad6801f0832183466b87ef00f6468c26884f794b23a4220cc4610516192497a942e844717441948387003e014c01c8b65055a0dc420c91ad044510662e8801f00a62d941b7801527462f6c2e88329070e007c029803916ca0ab41b8855f08320a143068213240e39ca20cc4610832084c17f822288330804145864903f251d2194c01f0b462f2c02942db8f4a0842131c55911fe090411b869084232dfc10842238fde5622108c9af112608ec4c2418b8bce34f200fd327003d035696c8d20803f062c10784f72652062c03c8a61260a5364108807510ba01b406a95ad16ca0b6c3da82af056206e4506826314f6458c5ed8be9198a0dd462d820304fe09f400f89371cd2088c1948d43091254f2194d0f71f5e40ec4f990f884470d2cad684a909c611241ae88f106fe174c1e386ab0831007e278855929b2299c664801f0b36021c71e83290445299e7348dd9020e3c0a530c20b0315098e131818a928f0ef480447bf880e5094396401f956a2acc356801e8f6b2174155454b9d1239e227bc18b041e0844190818b016202cc03a885d031a03542e895ad16ca4b64690836f00424a6429f8c6101ae39b4291947b17b5062e0c580b886bb129c252844909cd062e1ae80d504220c842e88051292e1514aed83890afa083410282ab055e4eac038927b05624a740dc91631a3613dc3558a7b06e60d2ca6c8ca505b615640c58cc9126e152a0c5d4d918b2062c1f2837f07021624a718b551c6a1224850953d15591a46a5b8a068b13008443988588a97556419582350e8a467492f90ce88b71204565418b98b20f941e284bb08fe062a1e2c3c50833551427f401fa9b22a845018ab314ce2a344a38ab50c2a03d418d801e86bb02e420c835d0b16525c06a82112542116a20cc35d0b16525c06a82110832116e1c38cd888330d742e585c906de162c2c7949706e208441909369244a02340e18c9f0a46178c2f68bbf0d22) (ReplayFast.packedGroup 6 0x295c7298d050d3a17bc7344123807a014c01b803b007246cc056836d06e2088c24d8123075a0f741f08b291d4e253c3f7860d07d73f44747936e875b0eb45949141072e53441ca8ea70426145c28e8575185e1fbc1868623185232ba1d6ca5918ee1f7c1ef82ff06620ccc0b8868d0d1612641ae84e307fa3ffa091c03d06da0dc411180ad00a600e401d849b084e46cc13b826908362e0409195991ffe204433e43a38746400a091c4711ece3162056c03d06da0dc4111849b041a0814056809b00a2258c6528b9700e2390409193ad075a2eb493785771a862e2c34587ef045e547452c8707124e26ac49c8b0b12560f9ca7e43ad807a02b409193ad06da0dc424d8223040a39044b18051075a0fac23685890ade3434510446d99a628821f5c3ad007a02b409193ad06da088c1028e41292e2b5427a9590875b00f40568123275a0db41b8849b00e2088c4b18b97194a0144102820d07d60eb42c6860f08da4f6c2678639293a19c4626852288db162452c83d90fdd0eb64b18b9706260eb4075858887d73904a4b8b6d03722b5427a93d30b220aac74e860f1ef209c41bf8e8f05ea25cc494895716b61c72091c03d015a09f413481230653525c0d683532b322cd2091c329044600f410280ad1c8201c41b68963172e525c0288371093611b41f583130b2216242b68cd316aa048c2b4ccd5276608e4515446d98024f4c23a82c714410ca6134827d007a02b4038836d0446258c5cb9497194a0144102820d06e2126c19483eb06260eb42c483532b32036a1f5d3810b1a2d1416443ad862616442c4856d19a62d540918aca865309a413e827f0562088c01e8205015a3904038836d12c62e5ca4b8b6d00a208341b8849b009606e4600929d15aa4f4c23a8591051a0b1c2bb8f7929b20bd422f901506520dfc6898639067e1aac1d681e70ab10eb638587090ee61d2c1979363127e4bbc4914329a92e162442c8cbf09320fac0c7ce51075a3ff2056c03d041a0db41b8849b0446012c8d980532406357c01c803715b615a40568e9307220ce423640ad8936507452c80ad0fbe15dc63b40ad893608342be80ad235a4df43f78687054e09cc7478329057e234c503894b22ae2aea056cc7706620ccc0c786ab0d1a11d424c8f67058a02b263bc7ef1ea233ac8058f4d03b615622b4c2231abe15a474991ad1cad2b6e1ee8f1707c115a613f803d06da0dc402980370072480c8fb91b3040a0834111826904fa126c56d857718ee15a4a0e8d3d0e0915a67b38ffd1f1e15a442b4adb84d209f424d83130b22547c1f18563227e215c6418f69235a4dec5b384890aa618947fd8ada9ed309a413e82c9051a33ac66c8f6726fa24e41fa83e71ede23827b3c8ff07ea4eca42bc85720152b5628b8ad525393c5e18993bb0e093bce5e58e57872211b673c846c95bb014c01d80390592236c74d43eb99060fac1f3855315b9320e72b83a320012dd65ba83c11905398688b8e609c7f135ca994ca1934208f44bf4bb9a7062ee47294c7b8cfe4b1a319c2c918f646e201ece3f0016328401e86331ce63a9e17f83330662084c347817507c2450271fcca10e6d373e236839099433284319803d04461f7c36d8c98994318cc01e82230fbe0c4c41046339b9e32840288633007a5624a4b8f690fdd373e3198e72995b002c11187ef18c2288465681f303ea3d9a656cd271eb13286656800b0c66088c6508e350d9532b631987369653346c153857904de084a4fdc321195918ce1118b291d26014401e8223040a3a4c7208071124e258c0058b9716da525c1068dcf0ade0c4ca0e93db003618cca268a11097627ec3f78c8719b63de413890a11d1604c479649fba09639944fd8131099e03bc7784dcf8dba162442c87ef07b238fc4384b29807a088c410957d1d4e20842b78b29175a2db418987ef0d0e152c64383f11ef239446e790089d4f15bc8d992031d13346c3f74e35a6e630da00cd141172e4dcc34b8018870f3a9c9c843298d0e27c448e81ab913a4af44dc403d870e09dc01e8e3500a24e0c0d583370d16106c1948e729c6b09dc13491b32406106c7398b818f923cd201ec38704ee00f4005822317024e0436d8372994f511c5ed4b81a396088c6af8b8098eb3a2463a4b81a366002c1b995a50986284a236c46d288900f61c38277239609f413f82230e6e20842b78313270246cc0298a6112b600f42618bda894b2e9c252806b194d275e4eb9372870f3c5c16482690016088c7799497070e0dca493c9271c6a090cab94a11a89a2d9c9b18b8107ca28421c3d48b070e486c5624f7997f21a6278bc2c91e2e088ca4b8737104208142b78e41190e0e1c680916306e53c5e1118f169eeb1ad439c4f73a03a3fa44f98f929edf154c31289ab1fd93dae269815c82d72cfc0b5868d04de0cca64dcc9b1499070e0fa81c29ed33d6403485791ecf321c4384f599c8a084c1378ce5054e38fe30f929c8d0f1a1c71f89b68d0f0b143434f5584e61ed27a9c3851f713d469b182bf16cd3d169b991408f7311ec3dc4e91848a3a425c2cb852b0d0e6e1cd93e89e6b50544ac93e8924f249c4a44ef39de61b2a05dc87301753b4e80e8ed31fd2406c72b918320210e1ead2838716893c5e1648a1500a62ad434e861f0c4200f401b95a507c252a21cdc95907353bce8fb91b300a6)) (q (ReplayFast.packedGroup 6 0x28e2068c00d007202cc0588067063a03541b6805100e6052443480d101a618cc34783e100ea1a349d191ad003e2fa462c81b3a4564eca0a4c2c700cd01ce033831d001a00e405880b300a201d443480d100e60cc48c382070d1a1ed411740738072019c163938327a5019e0068039016202cc02880d506da019c0398869029206cc3f781e7003e0c8c34986a518f249bc1f08a1083cf003405980b103661fbc00f807506da032406980d1041e3d8c5a193b306a628ec58441b3864203449ac4149803e01d41648c611a421a3434e926f158a2882039c03900a2052403983ad27a501ce00680b301624f540394149801a03541b680390162007c033805110d202cc9ea82c90542032406980d110da0484630820f00f209dc92b827f040606cc510857701ae4e3c4d5855681af035c11c82431401035e57b84810745019e0068039016202cc02880d506da019c2b480d702921fbc7e68f4724ae21a421380d301a23d4c7e9414987b221a206bc0670ad2003401c80d7040608ba06bc00d007202cc058805100e721a4068807510461ed434e861f253a070c93e4067801a00e405880b300a203541b6807300ea0b240338b970d3a3482033c20f00ea0b24190820319f23484010818d0d3a2ec40338cb280e703541648321051a003401c80b10166014414d82a100e619dc0c6802101962e9c06b8a45029249bc1a986c314761394213820f1f8a3ef413b8203061e33641d08f8f1f7e0a048034149801a03541b6803900a202c4164832101660a840c68ba700e619dc01080d70e2e0484065829b0372318414682b1003e012ca6c827724ae09fc1078203084e117c7e281b3061e12a466a93b303ce16d42d985530e1629fc8b58826807300348d980390cae00e4006805302922fac0298223235a311c3478ef2829300340298beb01aa00e411191ad063a0034029803b23660db41828c4702921a349d1827f041e080c1348f67276640342c08856807300340298037007600e411186cb040608aa01cc00d00a62fac06a867d044615a40068053006e00ec01c91b306da1e9460383eb0fde3f449b78e8f24ae113c2388f6687d70a9c59f869d07c231dc13983ea8cfb00340298beb01aa0b24006867d00a600ec1b68321051a05243d2827f041e080c1348fc5156a40542b183b710ad19f6029830b17d5195e1ef807a81ab298402880d50d5619f49d687ef1932003405880b31852195a355c0d5001a298405880b300a219f4164831d0cad19f606a800d14c202c405980510642195e064886881ab326406a43ad801a080c1d64575805a49321d1caa3046a288a0d9cbb924fa30045ae40d594c203549d6827f001a298402880d5058e46b4319831d016602c443480d30d1a01d471b81b2861f406c7b98fc281a3034474240d5801a298402880d5061e1fbc1078a46861f21a403a887107b21a7430f929d040649f206aca61001a01d405880b300a20b24190827719f221a40c68bb101a6095c8a6865704fe25ac5228d1d01aa4edc46d85750d1a0c3c93783a317b5195e107800c8b570ae452f45a79f02075c87d4589992e217a2b4c3210fde30a227acbeb0293050c0a4869e89c30ef47ea449b83522faa1d1c3210036034c1d1845c88db445c32b8e61074a398a1dfc7b9287d0eb6117927e87470c8442e8bb1031a04642714329865239346228ff286530ca41de83bf1cb10ca680b83c11ca909864ad84610a3a0e2c21241238d8a34ca05dc4e108c502b613082ae8057391c016802b1c35022640383f307e2226a01eccd108c100660e19162801b00340448123292e32941d180ad007a0db41b8822300a2495c03880190836084c9d68e451eb20c343f78f63017621cc9d9944d124e12ec617867b09c6284483940bba4ae334c9d9400d8246525c1d1803d06da088c0289257001a008405d88730b1207ec5d681f314424d1c688400d807a495c056812306da0dc407583ad06a646b41948a3b2b3209a412b87ef19da418c83a907720e2003483c43ad807a495c075836d19a6048ca739497194a0e8c11183ad093609a423680db03ea56642088568893700f409180ad06da495c6698223276601441d18371275a3d8c510808d195911b692b80eb19a6539c13480db2b32104c20885230ad216ac9c18ac503860b221d6c3a3024602b4111841b275a391451043a3815a09ac0919497194a00f41b680510032106c9d68f5908d90226091803d06da0dc4a7a8bad06a602241ca84c9093509ae13583ad074639621d6c3bb0742393a135ce511ffa0ebc8064123807a014c01d8039236602b41b683710446048c8d6826b0e2a3a64365869d0d1e169c3e484750a0228ec56e8d1b272a1fbc3f18f6316164e3a135c123235a014c01d8039236602b413583ad165211b63f783fd9fa239241dd8fd8875b09ac09191ad00a600ec01c80ad0592236c55a841b0a2e481a135c03d024646b4029803b007202b41b8822316fa09ac52c87ef0d0e0ab4153868d0a024a5c51d8e8f075a09bc13895991da60afc0ed88d307ea3d321d6c91d1726305444e426b807a02b40298b7d024646b401d836d06e2088c164849b084e15dc1358277156a285413f8269083607e434685012b323b4c7b48c5884d7115440d826a824700f41118123075a395a0b5c2c702d50eb68d98053006e00ec1b683711796) (q (ReplayFast.packedGroup 6 0xce4284843f02e6174c3f7944310c910fe21f836b008a1b1c284817316ca456c2e9847510ca1794a21875e8bcb1b1c8a585d322b6140400f9257067211542648e8723a6179445f86a30742236a2f2c92b0b661204256c987136110fe02286c722b610fc02283390a1205cc5b287ef0c660ab221fc0450d8e174c2ce914502e6452c8ad8b65252e140419c801f10ca0dd4256843f0fce2facac4443f88e62bc4077843e895b13244ad443f8bca474c21f821087f332ec29183f90959258e4e5848113a10d961b282bf058a2a6a4add589234610622f3c2bf0bcd24ae596889c90d7168c71e41f983f2547242dc38f00f5216642c81d303be35e242ccd9d03b23d2a279c0e709e516ce4dc823b13190e3e03181fb0af501162d98ad90fde011442c8558808b16cc56c87ef0a9601141b58c61071d01162d98ad90fde01141ba438f857e0b149a9404590b2157c5b2804510b6458a022c2a9055a0964022885d0a460e3c3f3485989d218842d1936910b116ce2d992570b662f6c5b28a0d06ea0d6c20c958909ee468c273849517ba11ca3abc52d0eae0d32351cfcf1eba07546e345b396ca157c2d986a30ab2072c23885d70b46103402388748d4716cc56c8b6510d6157c00f836b12561a8c2eb88ff036601346e445d798c2175a495c01f039a072c98e826303663f42435cb6506ea458c88e885b808e168c42cc8711037006c43a45b396ca007c2d9881b0ab221641b5845108dd2166076886a903716cc075881b01da2b645b2801f117e21641b5925908a211bc1318fd1076e3f5242cc01f10d5206e2d18bcc8b6724ac2ac85b3003e2834ad68b650abe4e7442d836b268e11bc9d188650892206c03b885890b716cc20c95892346018c42d9366926b1834205c40b08c124ae00f895b10ca168c56c892b06d64d1c49a495b8abe256c8ba8bcd14ae0804291860d18e5256e45f8ad9003e2834ad68b650abe24ac1b5893508ea11bc9d1881b089201dc5fe493584c61b6240dd347153e4e8c29184e303f615ec031881b076e0eec733492b917e21b452383b311b737240ea8f5e917f37447b281d51fb121b67e58dc503aa3d6a435c4190ef2562242cc81b10af53245808898904f19345ce481ba0ee41cc408c3c31cc9106620c905f2866415a403c93709120146a9e80508fc741ac312906e8f7337240838ef08f67293415f8c9a8f4b07747b2409787c2025c94c471da3aa54e47e8443f887e3bac22090608e2f17ac291470b990e0ab2384c89d0586223a383d2e10a451b6666f91d286b314fc1ac46ab990e0aa234fd49b0ebd19f62ed91b0887f10f421f8efa8cef458c1bd406780ce0dea319d16306e9181e0268199184918069cf8b228baf175c23a450d8c0e143430045b3a63a16841ad83e119a6024c01045a78f664a62238d14d223a11bc23885470bad072e27481c922c6072c07f95ee8aaf21ac685905687b7253c1ed44f592e622141fb8976894f27a41fb889c872f26ac49c83970aa6014224dc95d152e0b8c53943ebaab60cbca398b1e80a3014453582e715750eb6a7b8b3305ad00ee587803a874716145e0422f845e24d454e82e714c506ee52489b7037628121cbc9ab1272154ca9e403b90de18442c6803a861f0fd4a91422f926a0ba41718a788447088c1f983e5118d088e5a688ce83cf240417288be83672a9c47f414987ce2b020a1ca91140e2ab4a318a6a81af035c240847b1535035e552848715290346a7e953d01a212044a840d185d253ba064d0ef1f5e4384140903a8167120457d4051aa7a252a01dc6610cb627ea01cc17b0db100de13e8c28801b00e401b86a106de061423a800d03121a941f081770d2645141b88323063a0524111820f2b4a28840f34037801a00ec01b80b30162032473d403b801a00dc05980b11cf6034c068803b001a00e41b78149168639ec03c80b10166014411183712b4a3aa42b0921b1cb614ec6908e53072e035c8d6938105fe46e4308868b16aa117206bc7ef0592083c20c80d7160a4e3c1f38d08807700dc00680b1036500de0a1800d00a600dc01d80390292088c1b795a51d52130c7298e9b044646b4509414381a200340a4803906de088cad284c31d52014c0a18039001a088c02980371d520dbc72d81492b4a0dc4307859103cf0e5c4b541438c222fac9368bda81ab0fc449b40d181a2035400680b300a600e411195a502920dbc261849b17b50346006814901a2050c0648e7b09ea00820a1c00d01a200e41118ea92b4a05241b780d503ce08bc8d691450a061a34345868f0d864e8c1f08e9919164634028807902861392117c0d5001a034401c814906de08bc73d80d316862f6a117c1e701aa0034068803904463aa4ad2814906de0dc48fb948b1732130c1c88c8b1b9e3ce463a41e7801a03440d9c039044656941b78371041e522c1f0918d12d5052603a91b282872e9c25340d5801a0354059805309ea0034059805300720dc4231814d17d5035601c800d06e2034467f8e7b00a61a7c06a814317d50356006803906e2034467f8e7b00a6118c3d28bea81a305f4058869e80e73f8c8078fbf1f1e27cc806406792f2458a01cc00d007202cc033939700e6035403391ad001a00e4058801f06da05249c1938100ea18cc346868f27460f840688559276608e40d98cc9041e169c2c28a2708fa) (ReplayFast.packedGroup 6 0x2e64acc80ad063a1b1432f8ccd058e16345cc820504d20cdc0b9817512622a547b39257084e197c69583e3801a284c1f14a95952a44da512c4c514492b361b0846e918b23145098fe2918b284c5e04887a33254a446282e3110d28561fa83e915c5060681690a9215e060484b4903963a2c344a6411b823601aa470c64916e523660be8add29bd16262c48185125a24c245ec2472a1d1e565aa829f061d10462c893f70ff2295caf48ae88733006c06d8411073119de7df900b1d9e403c7f18e511f1e0b34098862512750f8e7df900b1e9a403c6d185dd0a6a077461543ada1f2189487a42a3a23a2bb41f142a18c7e0eb40e38522853f2b044a79134815b09f45cc80ad06e20b24ad285612436522c1b586db0642321c34c8a67053e495c2bb845f0f2a10445ce830f1d9e041c6d1429f815a486c75486cb040a218a14dc29b09020a7c1fa83e915c10a7e48183e711c10a6e14d83f507d22b3214dc8ef07ce2362056c20d17962e6413e80ad05920a6c365800d06f6458c14f937d0b2215c41468a1504d233ac45e8fbb162e3fa214fc2c906420a34124829f0c4219da14dc5910ae24fdca8f8321045a44dc14d82a3054205f40ba88670492036c2248502917b26ac02888bd175b01345d64b1d8966131455740ad963a0b241468bcb04fa15dc13480ad19d619de9d988ff07ea3b3c807900b16f23efa056cbcb001a0b240568676963b0b240068bcb0d9602b62c68205015a498446f837a900b20142248b1c900b20142374bdd861e30e2586c4b1128926f64de8b0d13dd027e6d2809f1ca92f567f28fed1f7606047ef4bcba4ae2e625e0d135061e3efc7fe900705023e3a0c7d135061e063c8044bb99b3e0f346d04bb19f8e404c7ca82812009288e51188d2975b36ac3128da6917b120444088cb05c622f25d1c7f906260f6c1874ac5958a0fc41f98904973b2b041f04b5b83e62d6a5ccc00d030d15063308540972713644144b8b9cfa263c4f7823f113d2e0685b910896fb382c0ea8f8496bb2c941f78ae4964f112c5934b19845a2d6c40e869d15e12c3e5879208944b12cc58c4987999252dc5124777930e1dda5a2ce0503aa3e0a4b4c6db06f916961f085a5178505fe2b0948b0a7617ac0bf8ba292cf44d418745af8b5e4fa227ac4f5168a25a41fb896692d312044b44b5b905608aa5a6c1a707ad2d162408880963f2c7c7684a6f9a5e351417a81e314dd2d0e4f889e9097a24722c4c58909252cf68048e8b013a37fa59ac245046e28ba594c71113192c8648e806f11392c7e6b5809d1c552c3e6b2809d08652c2e0cd94f2961306b4acf45c78b8e451242ad40b01dd1dbe3b788548f2b1464a178794867f196c330860b067d13ce0dc812d09e527e649382e31612564c11a89f89613090c6504af7998a2bda582c939135626f41229528960301344c4430f98fe0c3a57bc8630a3220722adc4db0ab52b760be817502a902b660580ac95b708b4431822b0d3a1a5c41580cd2a8d2b564159136815b218c1158183015a20aa565d2f50e420e621f1d1630392150c01f83e291bf447446ecb3d24651c1e16b817b0e0d0c3e18788dd07ce237a06ac0d512712b1648083f51641050e525848902852b060498bec957b00fc1f046798d1e19e2553caa712312ad66928d16954f22644f389891eea27a2290c68d0a4128e651c8876947f4edc164433f867e2182498c93d08e505160a581450319061e0c3837c917724c452f82e7147d21fe464887f05c622ea117d2f5045d2a5e86690bd206a0a047d34a95a95e21ba53cc85f0ce129be79d81311d29298e1f78a928b131a5c2c44a6185b20b5c34595028857130425f891e885310a42154a458d1a291252cca9712ba0ba457c4a4da29a2f6a31ac9eb1d4a26d22f6d2290c6910de97a95110bd910ae21b90d1085644022f6c2d905ae17b4a134a498aa61702522c6950d3a124a51cc89f05ce2232515c06f01511506304865b0a822182513cfa1206242d414090be927b1a5434e86a1092515be2b7893c8f9b1f343244a2391860b8c4424a158c86317a508c2bf058a2a42384c709051510ce64484331cee39fa502c3b307424232500c90f00de223a4e5cfc91b86027472f49b190be19ba4c3cc1b0142028c6a649798d822af42e947779c963f8c04f8d9a87370e6c0ef81d31aed1c1e39082d702fa2f5220fcfa11f5a3ed21fcc4f90e0d01161be83f9083e011419c85c90d8e157c3f783210b162bbc6438c9e87f301144bb871d083e1724363801f0a12162c0b9817707f255f43bb892a92ef083c022470988421d8a2f3c5e70e1125ce9f4821292b744a4845864f21050aee15f82ba9217227c44782e5111922fe64e888e91273fb47f5864b1fcd0e6e7a481d91b35097610993e904ba0e6a436d08f21320e9c852479b80ba33020f3c1e7119d1dde4368777076a236a3bbcd4b03aa38ca36ec06917011a8e447887705d2227a30cc1831a4d179648e82bd121517362e686030515155e2ab85e5077a29ba2abd05f21060e94836441f808a107c1be85c90b96157c2c5820d040a1fd48ba8892883f0df402286a3003e157c5778375041e08148ba957d04c6155c36e835b0c324f6c3cd8495083e115a351c20d0fe90ade11d82b712f9011602285d08c6701dc59f45e5a0b60eac82a443f90be1dda022c0450d8e)))) (q (q (ReplayFast.packedGroup 6 0x2bbc6468b1b0bdd00065ed826904fa001c157800108164d1ca34947d06d64b141644001840a0abc31f851904d209f415880070b16083c1b085cb0b9200041908c8713b227ec65e85e90c7a0dac22f84a901422b7493191bd0366050a000c42706b20b248ba831d25d2000465e817506d646f42ac88ff130e06cc11b8c5886c315141c4837b06fa17cc57b84492a661c220a1c55911fe261c11b80830286556453f949510150abe0038aef0abe0abc1b0837a855f001c577855f10ca09a413e820f040a15141c4837b258a0b6466282c9055e00e447f88070eed1c262ac88ff130e08dc3f38bad0e111f9e0268da48f2b0d6416480448ec708ec4be46778cee23d425889008e134d6c4bd84bb16450f160d083c4813f027c47f4705897627aa050c4e319a238e204fcb3d0142027a33bc4b9095623ea332cbb11fd9197e4d587768c571f9c1ba461d809a221a30cc8d31186241c45888850c622052140cdad1b0a372c1408dc68bdb24dc1f988868adf041c6ee456d9b9a041c77a446983aa11a21d6c3ad14a513d625d8a2489b31b0ca9744af8c3a2b320fcc64303f1048e18e8122822f0af408b44a5977e2cea234c5b7186510460ca84688193032485043e393c612bc4f443db87b60f7412f8ac0875b0b0c520435f86be2e721d4c33312660cc2124d2cd072105fe06c85f106b903a6074802082ab056408c811f0849028605180a11ab1046e4f482bd133102b60768c8e80cf0fcca8b402b821204346b34007841e019c00380ad034e09f49078b99058e207c0aa8a6915ba047c2b7820504d256648d68c4723821a3434787f9082238dc14f830f1189001e1078007239a00ac3f78067035238fc40f820524ae046c138817f0d8613645c985ed29562a54365417fa39a1fbc20883130b11046e0d4881f05164dfc534826509b21fe2015c20f000e473403381a91c7e207c1029257005609c408d858d09b2446466d411b86424fdc3fc831306ba186436582a710ce0514971402b8352207c71f8ce9239a0a2c9078add2a221c1401586cb24120d941d4402b8c32046c96b8020800f001c033802b01da495c0bf41bd8a32186ca4d417f9d521c62003c00d005609c4102820f00ce06f4184864701da495c073812b10c20d743658249000e05fa1aec82b05bb21bc89b4007801a1b2c12487ef12aa52ac7e48fdb1f960bb4694852f0e823f4c3ec80068493187c154921b06f907fe15983f32a1106f603383df0ff24fdc015806701da495c073820f04e20c4c0de882b15d106f63658bdb22a605fe3f783a88057019c095828b041e29a48ee81bd0c8e156c7b586650cbe495ca88817f00561b2c114862b0fde1d8a015c02b24120d947628fdb1fae07fc7e941bd80ce477445e418f801a1b620b5cfd31f923e347e782811f7101ae346893c80cf063c2c8856d2a3e0c4c102820f0db61fe412481bd001a019c5cc827d058e09a4208806b061e02243ca8ba326860d6c27a8a6f12e22892035c5910ada0c4c36d857d0f5e003433b837b072205ac0be88d906ba01aa0b5c39114260d8c25284e300d70eb44b88e79154d019e0c7951f062609240de833102ea259c102818f0626083c124833102e205d403593f70ff22ba42c8856d05ba0ccc346800d0db606f4384835d09c6019c145837b11c2458c0b54067a4ae109c00683130db609c422880671c6e0f8a38cc00d06f91c260c7800d12d1063e124818f0fbd18ae12b8259127109261248205037a02b4006884f24c21a64187862b0e2a1b62315c62b2a411a6690d8ea910c5092613882050d32164489f86db037a02b42be800d13b61b2c38485691d1e3eec7f68fe91f92366c124936f240a06fc3f78621108e1c6243dc98d0586260234cc20504e248842c6820f037a02b42be800d13b61b2c09b8e8f0d323f247248955144601bc49d4699a6de1fbc2a5868709d2321c15486bb03721c6209bc5692442158490d948b0a760aa434c87ef1faa3f2472489551b3204dc486804d10f5276e56d921b15be0dea4b7c4bb177918ae314862b21f924e64378e3c8f9b12ec255896e8e33261c9d9871911fd06f68e581bd0f9a02b445ec28b2a3e003445e82571c7a213a45ec0ad0822213e36586d88f9b1f340de86db015a0034427828d041e0814138951f0626186453082ab054e1a3456f837d0a0e495c2288175084e44dc365870917a9213e36d80ad0fde0814138841114c21b2c3848fc88f9b003492c81bd0db60de436d80ad040a09c42c88adf227e295c38486cb1fda3f747f48f491f92366c42791228e13221c02889391d1e091c11f8b811c6222f2362d0850c4a42020dec6c3239206f22c4c6cb075106f62bb81bc88431b2c74741bd8842163405686c3041e081492b8589297203bca6680cb037a09ec114870507511626323828b0d8a24f421d87cd159a11c423785230ac216241ad8b19294510ee2748ceb08764532210c0ad0aee16343f78c87084209c4a5c87b48843495c1b287ef08423ce4274843b19d51086145820f24ae10840068365161e179a362c28b0e1210841148fc91fb639247628fcb005656347e9452194ce31845c88a7a831f02b4958818e866f121c23d89da831f02b413e8b9915c2083c102826924ae19e4362833702ea44dc0b9817114f2146418e85210246163422f920b084a0e64509818e95c3) (ReplayFast.packedGroup 6 0x495a32dc311041e1ff492b465389b60c442ad845906e219d4329800a8c07198c32e86030e2d194e05b92591879192600084828c7b157c31e946d0a4518f6360858f0b3a174a052c19f014918aead68ce28c3345f410945438a861d7c2e7422d845a3c541d58f0e8bc73b741d38eda885336fc6d7864d1b810d0621391e90851008e1a080228b9317242f1460b8c0e2a2a00cc01f003103a60748bda8bff0e0425a45f38016173a2f7c5dd018631ba2f4c6af0b0a170a2f1c35b081e4c2c1f045cd8b2e0f9c61d45cbaaae1d34372877325aa02aa2e4c35b0b8f1a3c2e345bf801a02e22c5c00d017915fe2bf86bb28ad15fe4f386b513d10df6315837c8adf0c7419087ee83df159c0f745518aa22e7c5c4456d8c1e19b22a7d0c5216a0eac8604541877a300a290c0b9001513d62a785fe891f132420487b10a0e1a54a28446d803e002a0e8cc09157a0742231cc0505b504e60c9806f0271115e00f8559130e08e49d9415b8d1a2b9a0a2c1a502b6039c0a2444f8d8626c220bc41709c911260d6808f017910ee3278b83203d104e80b864d203110366a480111b7d102e2218f2c828b21cc0a243ff8d1e1a5c33743e595860f9457a42099bf208221f1c3e312390e3e2479370871332844d34373a82a0a8a1b3cddb06ce37521b4d04d205a3db485781bf21550d860238020807b00f46d4435f8b7e0d7c86a852b21a50d7e292852721ad0a7e89f829e867f0a9c155854724a90cde29786d4853f18fc291426183360664467414d93ce16144f541479136161444f40fd9fce406480b8fc113e63e42069c9a712fe08fc44640a187623fd2020c61d1355006613e8019017609dc005800d06ea1a0405d846108c6018c8d1807b22960d6c1ea8261029a1a4c06940198626157c21f827d08c2118c134800b001a56b41ba80190406335c20980fd01424bac03b814d028e0b240108321008103f65b2827d235a1b1c164914b01f902862af800b2b5a335c5b280a0807b360c6cd8dab13e6365a00cc00d06ea2d9413b827d04260a7c01e92eb15ba2f4400c429f96ca46b4363914b003100f621f827d08c2118c01e8b6110ca0a7c3ed80188627002c2e84019859209f407e80190a4634040fd8cf881fb147449a88df06d203f468042f596fa078c0eb8d7c85b30e3c0fd8212850336fc1de8dba845b0ef41d38f22841337b46f283af1a9d06be00d840d1c6d050e9318cab045904de00b835e81930cdc4b1409f88623fc2048c237140d00ee0d784e680170834000c00d0016027c19180010cc2196c2c78ccd019200ec00680010016196c330858f013e0c8c66680c9028657dc3f7858d0cce0cfc3058bc92692218c048820924ae11b2064c09f0646002c000854106f5027e005858f000209fcafb86cb0512199c10782f50b1e09fcafb815d001a08142c6833f04e61aac91081370fde35d44aa890c8017002c14093f50001002e000814305020814107828904e64fdc18986db0016113c2299533013e472c281800d02ea1b6435386ca813f164460b8313000e03245d1830f06da0d6c04f400b830e0dcc0058820855f1ab4329428180020abc0a1925705010abe0008361055d071e0e38870855f0034000860d15de050c16c858b08a65804227912b0fea0814139820f2a660abc3f785e70a961aac34882a1163e201c2b742af801a12bc1578959000e15b21b0c55f1ad10b660a180010503003402281b9025a0a0457785e10bc6115c1be42818abe15241bc41819a2a1c1448f414384fe000206dcb2701b5001e27a897112ea12c44b640018002163c00340d1833e4ef40524001801a000201ec03d09cd014616b8721166500060288007000214240bb817502e61b1c94b96012396162c102820f24c603442af85c915de173467792590f29034609d83890c7e510c69587ef1aea26ac2054051800e162c00091cb0592321c146850902ee05d40b981712c0212a436392970afa08141078d0104d2498c8b182d702860dec1ba91bd08ae495c224857f084e014432f892a80a306043bb80d100a201342408b391772368a0c0c8870c322f54240806b80b222a2000c0070b16081410780010fea0d84138806b0c7e4bd416c82d70e422b2c577869502f6032c3da855f24161fbc20584250502156402688fe80d7001c2c5820500020d8403582710fea1fbc2a5828d0876336c355818300863314931929906f2495c2288455084e03b43488807030101ae1b08271000e00043fa858b041e0814290855f0b922bbc38e806b01da039c92b8ad5008a0ffc3ca406b900e23fc03580a1191a19dc826452184e21fd4205880701da495c1bc8adf0089102e62a89cb1cde22721b0c0070002162c14583610abe172c2e48aef28ea17340c28b37126215621b0c0010516001c10283610c7e4bd412d8aef10ca0d74290840b07125532290c1cb192d102e271828b285e117c5ed436180020a2c00387f50b16083c1b0806b08761fbc324847108e611bc6ba803906b626ac42b904a86c3000400387f50b16083c10283610072102c3f78c871a0233141bd440b8e3a23fa1b0c0010516001c3fa8205055e1fbc12c825706ba001c00087f5055e179c2ac8987046e1b62157c559100e39ba000c269000e162c1078205000201ac0a192e9059231842908af110d5050e2c5806b02e205cc0ba920b235e)) (q (ReplayFast.packedGroup 6 0xdc478d83b3076a3d0c1078e2e80870ebc871403f837204b45f5803f00861d52077c183055632aa065c2cd1b290106449843b082500f60a78203041e082c144827d04e200f407e816b02c603bc02081c5160a032c150404181de082c101827d04e200f40b1816b01fa00347e48d9902f60102077c20b040609f4138803d02c605ac07e800d0512053c107829f054203bc0bd89ab0c3a0afc6cb8d83059a29b20bdc20b041e080c144827d04e200f400680372b5e042ca8d925905520aac3da8c1f15be05ec0b985a706f103be0b1816b051a3eec7f58fed0bba14ac077842705721814ad787cf29b602fc3968fe481df003403680ef07b2486c1b442b99fda3fac2958fbb0bba109c30287cf017e1cb47f294db08a20d22150c1c513790a7e323820b040609f4138803d02c605ac07e800d029e0a4c14f8b0513560e5c30e8da6853f053c13e8271007a0a4c105820301fa0034144820f00da0da462a87148527486cad286aa852339d448e4163a27e0a840b1416b80ee13cc67040fd89420cc428b817319b500f6138827d001a0a240a78203041e082c036803d07be472c3ef87af07520cc419981710d1603f40b5829105260b1415c88b711764902149c5e5023612f414989ed113a2f4c4c64293857a33744be8bd313350a46148899f057a27c2148c2c50b5505ae7e48fdb1fb225543268a8109122a1207ecb8b01fa194c37d94db281103f626d8390807b09c413e800d0512053c101820f0416113401e81c50d96498417a8b05137a032c07e810d1bc503f607e816b1bba42b40ef8585272105ae325810d1bc103f690e80dd09524964a6d80fd085240a481584310cf903f690e948d01fa22fc9c88995048e1abc2788597010a264c4d0890f06320a44149863123c60b3c49040fd83be0ae41b340cb8ca6496437d952c807b1134138827d0512053c101820f041600f4ad792590df6536c33287ef1f923e347ec8fb91f963f4c21889f2807b003401e87b31f9236647ed8f8d1fb23ee44f9842701de032c7218040807b0034036803d00a20a7c00b87070fde49241b4403d807a1beca6d87ef02d500f601e842710a900f6006803d01fa2e0c0208fea8693003403d877929720d2421389ab0c3a00f2226c27d0512053c107820b02a213cc076917724ae11342708653132e12fc2098fe689c31ecc7ec84e11f95128619983a904e21a34a4d43699b363f247f48fed03ca189c4f689b9113a443c35e914f11da263493089c685eb014404a845c829f053c13e800d01da13cc92b8044829f0034144820b04fa1fd41388203041e037403d877917d61c8402e94b9084e053c022925908a256bcb0084a1000e03f417a836b0ad22d9466142f586d20bd44d5414fa4c64a642e84037806e06240bb858a806f197c32e82890d361a4c1908323063a1b2c627866102a2053c6218c2d0ce2193c3d980368cc31974191831d0d961a9403d960917b9197e3498a708cbb1a94349865b88da174a329c95b20a6413432590508c7b09fc13480d28c0702342c545a5895612c44f545898a960fc43434569884e3d848128b4f070a41922adc52f0c0914ee00694d6824b04948f044db858a0ac42ac848909d2046a269c2bf058a29aa23bc259037911ae1c084b5232a2b4a226c6cb05122b6c0f881c504fa0a0c38a8487045203b40758b05179a522c62a41c580020a24365828304e211ac0e28229090e1c520e2c271050603ac5e68ad510ea08140fa81c50cea26c4291844d02b511ae43786792af652ba22ed3070fed0f5e73781e103be377a193c58f12f10c46522846e84474dec11182c110ad08c6223870e828b331456f817f08e103de0f988230385034e0a29043062208c48138fc701a600346e081df003e0514821903f265216e403c820304164eb416b9593205d034e0a290430462409c101820b1f8e3e5c817828b064e037407b8f5715b6074c10b898115b246b41ef87df0f5e2e2c069890928b21944a4440f78406082c11892031b8240bc8138fc7064e077c07b80a3207d05160a2820f1cb905160068fc70462409c106902f064e0a2c102806d18d6370404e81df01ee1a1494891e505ae05144d5858d19b61fba07bc88f07be1f7c07b8a388623004472e4309892a5052118c00d1b8209f40838ee682ab011c101889b293201d4662836124ae3004a70414b8c620b9c23540b79d060b34389873d05d900060008719016b0c4405a800b00f2052c92c80b6829702d40058079029502d63fd80b48297156c92b40b5862256d492b4049a74606bc67840018622012403c800102960a2405a414b8c7a194c0248079016a052cad28ea92916158490d86030a7614f4188815502bb16948c64155862201dc9d1926d252a05740aa845d194d057603c8175034e08c4365896a82970c7419186cb04fe15a2085c68d021502d618891792b6a18f49368ea90ac214ec29e8ca68093012418884db2a650126006863d23de0c4405a80391ed618f493680492a22158429d8476809318f490d831102ba00e456e863d00922d341eb817702960a2c51f85608297198c32e8ccc816b0a24188863d0ca609f4138865b0cbe0ffc269830901ce569490d86ab0fde052c00680b48297084c5e694150b1102d6144865b02962d8c05a465f801a3504005465b862245dc414800d23ea0002329c65b0ca6) (q (ReplayFast.packedGroup 6 0xed471640319e620dbc6b6836b1e32447475580311da9003e007855f04ee002413e8f0b04d23b9413f804b006a3cdc478842d08ce0e145ca8cb51d560a34166875f1d7e07d4291815b0ba500d61a8827f04ee003c583800904fa3c2c025803500cb00341ba4035803e0dc46b68f312b323cf4b00864f09fa24040518ed4801f09f400482691dca09fc90d95a50ac23aac29e8f1d001e35b41b88f191e6201541c28f37076a0e741d88e2d1e4e2f9479e400f801209f490d8eab0ac214f429895a5291609fc1348ee504ee3c74785800f1e32495c7988427070a3cdcacc8f3d07720e7c7168f2700c605748c68b9700f5003e01a833d009617740db852f00aa448c1c287530eb23cdc36887010f820d5c1c1860507963c9c3278393092a3cf2004c14f078209f413480091c3a053c13f804b018e003c70c843d13e5003e13e8269001238740a7834b001e019413f804b018e1934a0a81b50866110c24a8e2a836b1234025852b0c0a1f3c3bd84071c5212541de8e2a829f053c13e80091c4609fc02580c704d2387400b8e1900d201920a7c27d036a053c1dd8f10829f09fc13e804b018e005c03283bb1d7201a62bc925704ee09a413e80692282505479a86dd029e16b409b9373174e0d848a18398836b09a4008400f801209fc13e804b04d217740074065801209f403283a1075e389a032c27d001238941dd8f1e802f2fbc4f9400f80223872004c27f04fa012c063864d04d2005c11680092b32495c101842700ca075476e8ee10aca176c14e4009802e09fc13e804b018e09dc13482cf0406178c1a1856713e6109c16685dd0c9a14ac007873b0f760bacaf983250b621a642b08531036a00247668f21048610dc65043439d6e0e9c75a42cf802e09fc13e804b018e09a402185e304061774326852b059e3c3c75a912d059a003c0da87bb0f9e13d4af942cf874e3adc2b3800f0f76504caf9400f8e1a02fc2ee800e845b09fc00b827d0096031c134822d24ae109c101806503aa3b741d58ee283ab19342ee89f3053a159475b4065859e16e475c89f31dbd005e13f827d0096031c1bb925704060f8400b83e503aa0ecc03241d588163c4200bc3770686125420183e104ee080c13f827d0096031c326852b0afa018c24a85fd17ca1474211801727da468c2b985170ac61ea402585dd24ae073403c867307aa07547578ec91d3e3b2c166853706cd075620984dd03aa2e2a209cce323821b2a201d1a300c601ec26f83eb811e06b42c5434384060f841bb925704fe09f402580c70c9a0fac2b389f3059a48241a18f2b07663c4a1a1c04b0a560d0c9c985b905a30b4439343eba4ae3ad41d98eb887cb27cc75e83bd1d690f8613e826906ee495c76d83b31dbd0dde21380c704fe09f4025826904060b3c1f089f306ee16e475c43e184fa09a413f804b018e109c10182cf0c9a3ac42b383e1053a176c7708edf07663b6cacc83b71dc50f862dc8ede859f0b3c7614377884e193429585dd13e6181414e87cf0ac61dec8be848d080e3aec24a8ebd076e3ae2063c27f04fa012c295827704d23b640068d6307c23c040638f0906ee3bf41a784271d8e078c2db8625165e4f5a14ec52b053a18121bbcd631d8e078c2db850a818f031c13b827d07c23c040068d6304fe012c1348ed906ee080c7598ec700c60d3c1b584271e063bfc2dc80a30dea3a8c1db8f072b323c142338b95051a1d7c3b3835887c309f413b83d987423c0a1bbcefd06d30ecc78140c7801a031c2be841a818f09dc13e80c706d23bf2063c37704ee09f47108d6304d23b641d78f01018e0f0c78340c780d215e49f4834f228216bc2fe8c81084e0f2c2468f050f7e031c1468403223a3bfa1bbc27704fa388413481f1075e3cd4780436984ee09f41e08e2086cf06dc19d85150dfe1f0406088170ab50d266b68dbf1c2a1aa46f642d7a2c64a641bb42cf93e63aba15ec0630f92146c4c0404380860af41d583a121e9010e15e83a1074e010c861405b8186177402d4043857a0e8402192591e5e0b3c0838e00859f0e8492c8f2f2b3243c40629257084e28ec87e836d21b6119c67e87cf22aa082c85142bda1c624bc1db90e9057a496479242bd80860e8449783b721d228ec876959921ce0af406285db088245543e7877b080a041c2338df706da436215ec20b2139010e02183bb19f5010e0218e8c85730ecc2a042618d8e452a090c1211c8506760ce82608393073c28c82dd03910ade8b383ea85570c944fc42a185820ada14fd13f159507562d083e102ea14220b5c1290c8a54720a4c3e507e205220a7d3490a924dca025c04b01fa05ac7a140fd801a0712025c14f009603f40e2d4d70015053e0ea82b1038a012c79980fd1ade053c7a18ed7014616e444d863d1e1a09dc13480b92652080c76082d727f5075602580fd1ade043477d41c5809603f46b7814f1dae075490d8eac8097012c0068d6e82ab4df492b404b9dae012c0518f3280973d040e28e2f00960dec0868efb041e3d0c2db81e30096053c10181551d8211a475641c5838a3d0c036804b0a4107161dd8f32829f3ccc0a78e2f08da0eec7a1414f88da3d0c0a78f2907423cca0bdc46d0ba1053e23685d108da3d0c0a7816b9e360ecc799414f80c63b5c236800d1ade007c3bc836b069e3ccc5b293a326fa028c47f40fd9e66) (ReplayFast.packedGroup 6 0xc6f0800904d209fc13e80290692495c011842700323842014c1310406356a011c017027a09fc07e800d000638542ee82771bc20024acc82031c0e356c84d92392851006600b827701fa00340018de1001204f4061826904fe09f41018d5b005204c407283490dd256641b5877b1c0e2e1c6f8401784ee03f400680031bc209fc70a80091c1a04d432780170406356c1dc8e02802f09dc07e800d1bc209fc70a813d001201a46c94003827a0034004827704d209fc13e80031bc614ac00b9257084e00646ee864b0046080c6c38d9b0ace06d42dc8dd8804735346a280290bdd00660068277000600641018d4d0776376200cc00304ee003400b95991bb6495c213813d04fe378c2ee80091b0e00646ef8b7928520a343e7877b00462e1c29a8dd7223a35da00cc00304ee003400b95991bb6495c213827f1bc604f4134836b1bae0e142338d77172a14fc146875f243623c40a1401784fe003413b80031bc614ac09e85dd036e0024134827d1baa0154681833b088e08c41de802d02561d4c3ae87591bba191c05f877b0dda1f048f9809d051a0b2424093d91bb6005c6c385670e0214c42b080190075005e00682771baa0ef46ee80fd0406016a001c13d001a03f4004801700061774295864d005a00bc01a8d4f0262073c05b84451b1237ac02dc309041100d6326852b24ae566421381cf1ab20edc6aa402f8012000c09e85dd0c9a00b400b800d005e04ac09a8203006a495cacc842713e6363a01ac05b1bd500b601684470069016e1018d8913e6016c2138de5092a100a017c0030c9a04f400680090d5200bc1018d8900d30b340e2402f80061934295813d0bba002492b84270c0a1f3c3ec80bf0e8247cc177828d064a0b22001c017001204f4061800d04fe01a401780cb24ae566410184271c1e365409a865105da1cec39f870d0dd607bc00180e4819737bc1d98e0480d335740349599078237ba034cd5d0786383a017c13d001a09fc065401784fe003413485df027a002413e8017005e495c213845f00d2056c29589f30c0a1f3c3e887d30ef61b4c3de81cf03aa080c6c18d910b6e1894af9850f0aa9075609e8017005e495c21389f3001a355c6a38407091a50546aa83a11aa5073e01481310bdd056e00b827f001a09a42ef8e1302b635741dd8e0482b71494004813d0186003413f82031b5636542db82cd0ace0b441294069802e00bc92b842704fe003413485df001204f406186470c9a384c704852500d2094c39487250dd61e043698b87080e4f646f9848d1c0a16d40ad812b0262138c6ae83a1045a37ea0adc46524ae109c004813d0186003413f80e5005212046ae8555040614d46628d8080d3193492b8427001204f4061800d04fe0b341738d950406357401480e50dd21dec203848d282a38141d08dfa805f09fc00682690bbe002409e80c301fa09f41af8d65005e19346f7802d069a15d43a982e7242500be13f800d04fa359413485df001204f4061802f1bde3824016834d0ea602fc3bd8253080e0b342468d95074e50546fd402f84fe003413e8d6504d2177c09e802f0011005e13f800d04d2177c09e800904fa005c6b2815b0c9a01a20adc009027a030c006827f1bde00b4296834d0aea1d4c09880bf1aba094c065c203019501a6295802f93e618143eb875b046237a46c491830406353a00bc36b005e193400b402fa4ae109c13f800d04d2177c004813d018638247028df3170e0e1423387830efa360439587610a7e0944129828d059a073c6ca802f00d2056c1aa4017a4ae109c13f800d04d2177c09e80090a56005c30287cf0ef607548c18b871aa2080c6c541d5801a37f46c683a100d237d209ec00d01fa002413b826904fe034c0ea829d049e36bc214828124ae0dac2138db305d656646dc85df02790bae6db83b71b750a060698db1005a111c20680350a26177c3ab83a7050216c46da95a517c90a76004800d01fa09a414e413d818a4554233813c85030a046d842cf848a11aa0eac269001200340ea82cf020e36ea167c269001203f4006829d076e293a0eac269001a03f400481d5053b041c6df41d584d20034004827703aa041c6d741d584d209fc0698009088200340ea8a4f0a5619341278dbd1b6216d431295990a1a0dec6dc85df0f9e1f4406291830ef61b4c6a484050aaa080c2328535198a35ca127c107001108b68d18063089201ea0eac34b0e31027605f809d020e34ec6ef41c5977647ea04ec447013906d66ee8daf0c96177414e415b879a37ea0a7ca09137608dc46a40c7832a2eba04ec52f0186177461040559bc637543548dae809f1b2432d4035866e3242004c27d001a002407e8d6d006a3c64013800f1e7e3cc413f804b0a4e09dc78582691daa17440f192f10146013c5c68f1d1d5644748b1889b058e023495089b708ba55d201ac00904fa03f402a800d1ada003c79f82771e1609a4772827f00963b542e881e325e2027401a8203059a3afa04ec27d001209dc785827f00963cf433a864f13dd015613e8009001e03f479f800d1ada38b476a81e3013a174405c92f1113500d692b84270a4e566479b93930c4a343a018c5bf0015003e007846d038a0dc45cc400f84fe09f4025800904d23b9413b8f0b001e3c741b5836f1e3235b4798852f00aa448c3a980bf00620a341278ebf0406))))) (q (q (q (ReplayFast.packedGroup 6 0x23400694dd0196061400f818d12be2bf415f80c3077e57340a4418d941e062423c8162830b066c192801f15ea296412182bf09ce283c7f382f3030906260b189850312032c4e64189811a0034a6e81891226066c00f89cf0d7a0c941f884bb2bea1e9c3a783650655062648983251d420b8c3b789a2830b1af4a67874d0e8e45ac3ea81eb12ba2be41d18a7282ef1abc9d8416382ee058a0bcc2f317c105de0bb93830912456450c417793fe032c9a8416395364e0c50e413b81e204ea002c0050621056e0028492827f00142f5413d800a0b4a09dc005031904d69b384092b4d04c60e98d7a825b067c1238597010a172c1a24121a2ae4af44c0405b80f201d4101820f0416000c9d687ef027a04c409a812d00b601d400193ad0fde082c107820300f204f40988135025a12a45fc885d2886007c343800d00da09cc12b810b10e621a459f813b008e486c09094d90a96217c29183f12bea15ec3cf837f0ed2523c1e341318406000c03a93ad0fde2174a218143041e082c098812d09d2016c139810b167e0484227845680b71fbc42e800d0f6a016c153810b15be28ec1bc41318406000c03a93ad0fde2174a218143003e1a1c03c813f0261050e437927c827f249c26280f4827b080c105800304aa058a09ac01f0d0e1fbc006806d026a095c439813b29b2152c423869107e257d43d087c7027a16147f583970b8104f6a3284d3058a262cab28aba827706b405e4135803e1a1c02d813502763f0c7f48f93059a134c4d5413b803e16d41cb8fe2826b3fac1cb901a8263000c03a93ad0fde2174a21801f0d0e01e4101820b00da04d43da81630d3a49f409841358d0e1fbc12a825706ba04c649380f50322161435792a709a60e22096c20f0416000cad792f91ea904862a381c681eb2d0452140e58b4613e42af81fd07f1034e2d1804e819f06a426b920f25f60082066c01b16b5032e0d68602818712f40bc40bf8016456a05bc1210c7e0d72058c0030fbd028e0d7841708e5027e07a849e813b1b1c32d40978b42196a045c5d1061d01f6006808b012e078403e4097812e022c6bf81d300f9025e04581df00f9022e045807d03ca07647a7408b9ae2369c0ed807d800635d2039c2b921ca0e9487b406980060a2a02ac5a126e6025a007c0691dfa01547848371001d0156781800d1d8e01cc75181d701fa153478585b700aa01f46b1407381fa15347638f0b0b6e01540398d6303c601f6051800880e7480c02ac0551dfa01a607e83691e15015602a8f09001a003e6b1800f021a3ba202dc01f05261fba02ac0fd1e1601541ec8f0080ab03f478580551c420eec7814055803e03f47858f03076e16d47838a3b009601548d19257099218949b8405581fa3c2c78183b7011e03f47858f030b6a01e4036801f1d8e00346b191690892078c4db891b13ce04fc8cb8747021a1d42028ca9d0b0a2a6201dc8e90b0a239a01bc4b3101100d60f882f4805f0a0c0028003051221cc06780cd01ba022c058808d030605d40be807d003e01b419880e701d6080c0289257067e32c4017821d006a249c5c28abf032213041cd813f07120e1c4c986f1062e044c36b40359fc646dc1d98fea805f060c0468175067e0cc401787ef148d00be002801f011a02c40ba833103060cfc0be8cb1005e2e141558035006e0ecc21887ef20f900de00f87ef20be3d6c2dc81ba806b001404681750662060c19f817d196202c401a8f771f4e418454b8def03b200ea01ac3b30fde422a017c02f170a0aac20f803700aa10c40698b45006901565138f7120ae216401dc217057900de6fe90712072077c01ac2cd071100be8038073013e403a008c47b162500163498035005e0014352817706460c74283801108ae17cc5104011806a004492b8005030a0624349817706460c74a40813b0b161b2a01ac011000600bc0c2869302ee1a841b8836b166e11d42838558805f00d40018011030a1a4c0bb86a12b3211cc0178b37228a156201ac20f006900be00880050d4a1a4c0bb8323063a0dc42e79145144100160028003185100160028c4900220dc40868b30800b00bc6138273005e309c1388bb3125a30fc09681db0a6a313c31385db086a0012017c037051200ba01bc12d037e313a017c1091765004602a812d063e0c8418e8011005e01b41018b5f181a309c00182cd18520a3c15d8990805f0044125803518950046008824b063e0c8c017803b12e61542017c055002204b418f8323063a01b41018b5f000600dc01782172802314c166897f13ea090445040378006083c01b869b063e1a4c191831d003e003403c8b37135619bc3078927170a15bc0708bb680ab00440968321064630b402a806d04062d7c6098c570006085c63681d3051e25f202ac01104962dec1da8c94807711b45cc403596da002a017c003181e00d46084011805e082c5b6803b006a08341378b6f0022319a01dc003049608345ba4035825a0c84191831d03a60a3c4c98763111500be017820b16d500be12583b5187100b629f869e805321942d181bd1a6d008e56083dc803311c466240098ba2226a001c009020e000a00bc1dd0f45000e09e800d01fa002413b827f000638546f085dd002e00646c982cd23f61ca405f87810eb61f3c1188ded24ae56642138e07170e50a46f8836b1c21006613b80fd001a) (ReplayFast.packedGroup 6 0x130c9d98559036e090c0eccda31e9a000c0ec8fd083eb07740d9820b00f60174030921b291608cc3658fe3100e000c0fa8fd083bb0dc48d6937d00f6018402e921b291608cc3658003007a1b620d9c14506d607f4105814506e20dac236855f160e07fc0d99347153e219429187db18c2215c11182c903ba01dc5b293a283bb138c003885b03ba3734321861c83ff01b48d69507100a0754363915b03fe08161028481112a220447988cb11d601ac4284205920e22c4469889d110a23e411a885083ff0fa40ff89bf15a22a244a88ac9190a21420ffc48115ca2a449a7809112ae104456b41fd861e201414d41f5a9ee1fba0f9c5b9074208646e3415dabc64a6471e886b291505160ae814506d60c2c3bc940b004505760a2836b26e60dc4001803d00d20f6c1a7877900c6195c9be815d0ae62e7466995a501f200c413191d082bb45f4268930d129e05720a2c36b172e14e400f85608183192c850404b800600ca023c25f00d100ce01986c90d8e1a342d1801f008e0dac02580c1002a206a060c00d274623fc38e87ef26d221c2025c033008e0dac9b986c90d8e1a342d1801f183e4e8c2ac88ff18b606dc12083e900f603e47e84047801a01141ba8145001a011401986c70a7e0dd488e81f5008e2f6c526947522a5011e00681f5008a447446e800d008a011c02582270b46307c00f8bd1282a118c03d404b801a0114019868d08da012c0f98c371c6a1e3c4eb404b801a01142d1926306b2084c0c18ce4806711b48ad40319de2081477580311c3e07fc77781fd0066012c108821707163bd41b59373069e2a7c1db8ef908da16443ef8a211d89012e0198ef50062387c0ff8eef17e60edc77c4033842e0f2c0188e1f03fa081477581ff1dde0dac77683711ac200cc1a78427095228ec5a7804b08ce176c1aa87650efe1004202848d018245f42b98b9c842f00c470f81fd040a3bac0ff8eef06d63bb41b88d6100660d3c2138063072a123454f8217095228ec26484d1169e012c3bc84670bb6007c200877d0ec20d541f393b2842f00c470f81ff1dde4fc477c83b71de908461a9925b0ef1082614b8ac683ff00c470f83a103fd07f6762820503fa3baa018c06d00620eec77c4205876a387c1d981ff841e3be20fec1fd001a35820fec0fd0ba23be47788ef703c616ec1db8ef51476012c31289ec83bb138c003904d03fe42820e1c3ed075903e623680390ba1028606d8bc280730004158800d007201140e181d7061602842d181c110d62e3c07b80f904ae036c5e391368143007c01c82b1050e002c18585e703ae0034022853f0002073423b931d03ba084c01f8b6525920284016854b0446024413981db097242840f7d0f70c9a43e20eec00d0562011429f801f0016481c1018e7283b70b1416189ba83870ac4143800d007201140eb80ed06ca14fc073886710d6070c23b8621054a444414483408387039c4358271005900e6006801f05620dac0eb846d18c24bac2f381db0a7e015401c84f324ae541c111802a807356b45b2830b25d6084c0ee80392886219429192070386174c16c86c70932321413541dd81da495a0edc2b103ae0c2c2368b6505520ab431982710071075e15883df0fdd07562649600809f168402741d3895e2efa051cccb0172526434680a310d106260c48b531131073e25c89de838f1ae40b141c5803e00f20dfc01f1a6e0b2436485f281b7036c03441bd82123172039c0730a9d02462d98241012106ee662807c836f556423f84891549005e00b8824836b005c9e841af802e1bf20c6c0170f5905be00b816e82a3005c3444143802e1eaa050c143201a028480b414382863fc41db8ff282870ecc4a340ef9d923b341d38ed480af047c099402781de44dc0164017804e005c13f81091071009e0138056826b123c346868b0269009e1448017905e005c013843d1085009e5f78017802e06bc41b80fd106a20bc013884302a220c4667877b0f9e495c22a814300ad054600b80272b32210a013c017035e20dc07e8835105e0034420802702a22d4441841519082054427684eb074e080c4198063092a2f9403d91a3045a15cc00f808f24fa28a458a884522d208f4554415182a2041c02b4143a2aa082c10e401781fa20d441e8017077a210a00bc83d031a03f441a882f035e20dc0da8057036e20fc00b836d186220b200bc841107e192c27684ef09d60dec312848b0f121e2c3c387990f6e1f44263801718ca0eac095883b0bb220cc3bc82030286458a0dbc371020e21020dac83d031a03f441a882f0c9614ac92b845110620bf466741af81fa20d40d783c3107906be41780fd106a06bc1e08842835f06bcacc8830835f13bc275842d199e1df43c3848b0c52000c41c418d887220ba0c4cc69136a08dc50141859ba237241dd8d4a82c7067cade408d970a08a410a808c8187030c0b189fe8187287406188a7090a28640c28481142e17241f48a0a830b030c4538a1d0d7206141928211090a28644c2804d101e120450585c9142d06160b189ff143a0b044c24163a35a2dda061c08d018628640468a1d0312058c04682bf03360c9400f8b851436120450b931f0b92287c2e68a0a81871214046c18902c6023406582bf0185032e0b2800d04062c22061c165040a030c8a092570406000c88940c3ab9a2f6a046c1630312)) (q (ReplayFast.packedGroup 6 0x60404a816d02b226cc09a93ae82b305644f08135271d056604a8159112e04d4596415982fa04b404a81ab01da05620bec6870b0a03b4005800d192505b6401818082b30c2c0b6413383024df4a32411f834e047c409817d02b103de0c081ff00be018407b8d190812074c60c40f783fe018402f8181095212e408f8133003e279c357814d023e26d40d9809501ee1d1c3ea821f2782331c32a85f501da117a0ffc4a906a506ce0d281b283030864108818103fe247c258820483ff086410884c5096607fc4f24219842210ac48984c513a507fe108818103fe1234102c219040907fe10884c5030212340ff821989020252108c30d0432084410e84a9156a13044e68649001a025431c821f2652128a10fc40928e10876108891904331b0c2548500842f0b0c096421189f612ec2484205922a04d448b41ff93ca04d44ee41d99a7e01a20e1c161251d06ae4e085c9090227520d1c4890129068626293e505d24c4a0cbcb4b282905f603c803c82df0dd401c837a82bb068c0d088d2828b15c4294412d87ce04b2088c6bd028900be017803c81ef066c24e40e587e60f12065c00301ed01ae59c806a819354240e182b2817f49841b99348812b02544f491ad017e27b44dc80e5047a263438a809513d205f406580c881cb03940e040ff98f64a02072c09513d202fc4f683f507ce22741f589c6817f02fc48e8095265a27a205fc01f012a27a436380bf01ca27c4262801f02562c844dc82e90d66227404a89e9131a02440ae88510e9a278c37b81d528ba2742072c9b9003e2274072812b164202544f486c72612263469686e1232e140404a89e90952135426589d113c60454aaa40e58b1e007c44e809513d20fa413089c6812b04444f683f1012a247407f89f101ca26a408889ed0c620b9c0cb81aa8223025448e80e51352044c07f89f105ce1ac400f87e51139039600180e501fe0254088889d003e032417886848223263407f89f1012a2474388808313da4dac56c809081cb03fc4f8809509f62d0c48e92cd03e226e406482e9003e227493089c707da039493c40ff812a13ec0ec89ed01fe0bec08884a702de07fc4dc8205184607c41f18a4b05ee1fba102c1d9022227b444e8095165224720ffc111113a03fc0ec89ed012a24749668b2882df092438a411181fe07644f693811372044411e876f131904469c089b903b2025448e819709f603fc0ff82b70e8a46745fc92ab131a08145fc92ab131a1d24397874d03fe4e044dc831505f607a49dc922105ee0444126899d052a03cc0b7420597f24b9c74089c683ff4e0415887ef29820bdc30f861b17bd03fe63889a909f607644f681ff13724e04253889d012a247438884bb131a2ffc3ce87df0f1a0b1c07f89e3254634d41bf89c705464d220ffc095123a044c0ec89ed064a0b8c0ff889d07e212ec3ff916d047a0ac43f7898d02ca03dc19a41ff89f607642bf80950fca24720ecc4fb14a207fc4dc86bf003e227404a891d03b20b8417d89a902261f920ecc1ff13721afc2c786c1012a24740cb81d90ada183c3e689e30c7613fc37989a883ff163c27d830714a21b0431585d30c1221920ecc01f113a0fb48a589c681ff18e42678302812b0254038889c812b07fc4dc81d9000227c407f898d012a310207fc1ff1372068c0ec80ff13da00042ae89f083b303fc0ff817c835712e4a74417d93da26e438a823d2542263207fc0ff000227c400f92eb113a26e40be8091012a03e4567409585c22d6401ac0351a72096c04a82db169105f607f800113e24bac4dc80f918f903fe07f83f3113903fe00f83f113d9039604d8715001607c4931817d05e655dc96880e52b6503264f8891d035607644f689b9001a032411e918f131903260ec89ed13e226e448e82e9032a0324262858501fd06ae0d589ec819326e406492bd113903264dc82e91a0e1d1c3ea835315060f9c4f189c70992172406441d993da27c42c289ed123a26e44f889e905d206541f88953159e052c4f187ef17ee26a207fcc7b250503ee006808f0cf603ec07f81d883ff000c1ef41fd929e2e5a0bbc58502ed07de44689a1048e269a0fac55f0a4507ce2d1859f0b422954a68416f843e05ba0eec81120ed07060e08ecf000604247e841c184fa00346d1810d1fa100ae01587b8831717043738a2a81ef070407b404782fa20ac0c5804683b321a48f241cfa43600cc94c41b385c250da029c05324de0034281868d089632e20afcfe11fba0e9c7f5405382be0d8c28480530365057e006880506e9033e26b815f174a1a3423a8363019d06ce2818453030d04d6264813482bb08ec19641458d721acc59240618b4a073c4f2405f882a27ac25f89cc8073495c00ac003002a4eb403a83712932007c0a2836b2b4a486c8c6870b14b61fbc65b8031041e47449ce810703e6372200ad2570006005423695ad04162c1c2af81b306d601b456c8033007a080c034803900c6017c03b81f719ae12949a38259040a1fbc8258fd1190a26aa01cc03308da2d9403d93a32a0e00e41318fd0802b07d40ee81b304160dc41b5800100f6502c5f5800b2b5e018402e815d0216566400a822b08de1b2c0ec855883eb07d41018015841600f403480030cae0ccc1d48331002a006c346880d253205cc754959683eb07740d9837106d607d403b921b2b4a) (q (ReplayFast.packedGroup 6 0x14ec27b841909c61b3405b813f00ca010c5fb80d5148e2afca268207103a4dca021c13f0a76106403a802d003e3aa4311813d0ece010a02ac60d03f900be0178049805a019400f8588805f000429d830d17f2015430784830266133c02d806507e20f9c29d802d001a007c05c932900ea05bc024802f0182023c09b873317ea21c42fe917d2bbe0744ad2807d2add0306032801f08b60e3a05ec02d00ca007c9d980fb09120e3a02dc30d00aa183c099802d001a007c05c807500924eca02ac02d003e4c5429d806507e2495c016801f2b12080c0b28043a89a291a017c065157e0dac886402d801a02e4016853b018206b40068353263e49bc3469499265202f42248ccb10e600bc1be847301b2036a016c53b001a00b41b583530b7e016c03a95991476495c224816d0b5205dc03e8042805b003405c800d06a628ec0b74029942233da008c66900222bfa013c1570afa000c02a817d1b8606fc5b2855f004e1fd400f8dc31b3601540be8daf1aee0e6c154828f012a222c01982a11325009e3fa8b65003e00a401680270406032c3bb9508837f06fc02a8dc30016486c1cd4055800606fc6cd817b00a906fe6cd8dd90b72055a0bec271000605620abc0fd1bc1051615f924482630654428817d05d2147a021c01f001601942da80428183003410580b880ab0f5c005402b800600ac0e1404b80061fd2015c1c502f6000c2af804b001a055c00f8ad9087e06fc10081c100aa0d2c098802b01821c0a02ac0fd008a0514739805504ba07d20dfc1bf0387003401541bf850606ce07e8212832f33cc1484157801a000c144802a821b000c732800d021a3552097c06f025d03d63188156816f125c2714065801a01942df800300b63722032c065001a007c0c3406581ea00340328003005501960069191069604c42df807922560a0c0328197016e26aa07ac5bf020e000c07a805b006103d61a58131003e002c89582830182019434280f5038105de6e890870f4a05da0d5c0011295048e26f812309cd02de0f880b6834b161455d41a18342000c7ec41a18342406c0f28da8834307840ef8e1082c34ea4300406580ca0a0c07e8160832f00346ec827d021a412a060c1a100ca0a0c07e81a52256065c06090a6834b4294895819683434964032419796ae07ba0b0d2590ce904c60b0800d00060704098819703be078470041979b92078c83a4131800600340e081310066486a0b0c06502c2000c0e0800d0262458c006837a82c307040068003026205843af8477183a486c0e5846d003e21945a382628263236c0ef813082c3000c00681c1041a082c100826f05fe02e459587ed02f62d9401682a9038205ec001800d06d61fbc8318f9d1b923d7c38e86f480cb0584032819706de04346f3419782f6430c0e080fd0e46002c0f1800d1bcd05860019056827712d49ab91ba825f0fa4987411d80fa08ac2108094821f061408e810f024f049c1dd83b92105049e73583b71ccd04760ee9073021f496406ec10700610346018842f088241fa063cf45032d02ce487823710f9029636581c0804f2d9401340a385f64bda038d31500e2002c05291ad153101c603880b301462bd42448afa814700340d6835324de4c7c05140a591ce090415f80a512be031c57a83f318fa0372063c0a512be239c15f8241033e49b457e86b3065e1d343728743021e2b0c06381670106030c9368afd0352496c281913b15e612a41bf928c818f0afc4738241033e02944af926d15fa1acc197874d0dca013406380d0814b239c03780a481bb000457e40c791ce031c08780dd1585043e120819f009a0fa48cd40dd857e09040cf895f24da2bf4359832f0e921bbc0d4806d009a04bc579812705c20b9453a9243023a207c06e8ac10276043a097c30b19d1049e0cf86b3065e1d343a184b10c5e4de41dd83af27862002063c06f11cd029615f88e704820294371874b018e2bea052c8e704820134052808515864c542e480b381662baa04dc06f034102660df807c80e70c3c039400b801606044e7400b8e3e015c005937d1235002e2bb91ad02c202644f084c9001627bc8d6809913c206ac0d2858702c2226c03784271caa1b2c0578161113601bc4db89ef05d239c43598193134e044c5ec812703421bc439a8d23050604bc715409982c2226c4db89ef05d204ac08a809b279a1bc439a878d0d6e271404c85ad24c24aa40f492ca835705848d689b705d2226c10581ab134e02bc3658fe6835701bc17486b303262f6409386f10bea1cd401e81d8834b058444d806f235a26dc17486b3032605044f084c91d2e082c856416182c209b44db416182c20d4c38f4161834a246c0c089cf064a003438f844909aa132434389c513de27849f281610d6d06960c089cf034a135c38f41a58302273c0d2807926aa003443994dc8303121c04a417d8386341a04dc09b0d9626dc359805707a501568b1805482ef4e5404a416d899211241ca415997c62f3a099c53b021503de30784d880c3064c037817680bf21b4502909f073a425202bc1810002060402b805f0952301a02bc4a901ee2ed40c080f70952015c03040f78952060407b813309720564030816d06264c340fa8641183215620b6c9e7029a022444c80ed012a26d4123819f0a96555c33f821f278218d471d85f508bd056609984b101ee) (ReplayFast.packedGroup 6 0x12e0258009010e000c048811f064e0012048c04b090203ea035c003009603ec0e58481023d012e0438009009600b40358241010e001c4fe83ed005501ae01682410012025c8e5808700d62834504406b8012025c8e5802d010e0244323806a813303f42a14097810e00b4004818901624bac97487f5001a2c04519892502e2009c17389f713b21fcc0fc81f50131021e0168009041a472c0438b350341021e2448248805b00b40d18988805b078400491cb041a03f41308983002f0fa40154009805a021c04b8113001207840c982ff061a2604064887b0135002617f8087012e005c004823b061a053a04bc02d05fe0c2c073408785fe00b417980ac802f0bfc08986310012064c01680950d5a08fc00580fd010608ec244818904c226b42cd80171326021c3788bd8810f0254356873501d2348c30a824d14f6025a004c02d012a00242448132801300b417f820d01fa09840be80870b360844004830b01ce0bcc0568113061a032431881d3032a025435c82e104a62c2c00b874d0e8a077484880e9090203c430980971952458c29f85d6805b0bfc113830b05e60c34016809f04820244491814f13ea02cc0c4806b8182120403540c18d8e03f42e895ad0ba604fc2ce85c7000a458c5b882c881674acc1f6800713f9027e016830d05e60c2c11382e1037a06b40dd81ef01f60b049f281950c62044c3a6874722d61bdc3a187d501ea030c04f80b3031212f4969916507761962059c0fd04c204d40b686b7037d027e0d693e50e8a03ec35c80fd023e18540da859308fa2d1c0d0402d861a0bcc1858235046e053c05981c500e61ab43188113005a016430a809f08fa062204fc237046a089c07e826102d6064404f402d861608d405982f3046e0714089830d029e18c403986ad044e03f41708191005a087c087818904c204d40b58049010e045c06084e904ce29ea087c48900e500b6356802c81d318c418d87350286086c16a40e79212243c11d81d8819326ec4c7823b01b502b64d0897f0476070a04bc4ad03c9024e1f3816a8037006c005404f8456218c023c183008d00ce4b281328043008403c82430291008612082451545006e0ec8247121d00560879588800b03f401981cb001a01141b580050d8e171c2e94005806613a4003802b000a2b640644005801a00cc0e58045000a05a401981cb008a03f492b8015021d001601981cb008a0dac002846f0b3a1a3432d400782f6000c05680070b4204dc0158097009e58041b591bd0036024c010807b04162f1a056c0fd005602b41b8836b237a013c0ba95990a12107400d8bdb021e114c00a40ad8b4204dc04bc00d039e0112010c0fd024d006e2a583f304a5001e04b86c7000e103c5ed4007800e168409b8cb6800f025c36486c7003606c401080e90d821a2c07e802b01262f44651838d0502001c40c8e71077642b200dc0970d8e1684073801b015a2e72073c5a1026e34c2010c5a1026e582401080e700f503a613c85a1026e03f4006828b012e1b24363868d005617441b581cf081e46f45d08183012632a43f780e9047a08748ea428b81fa168409b804505ae00cc2e842878b0a2a0c8e28a48814b3fdc1de9018803f007c052411d803e0472140c01f0bd902ce00f80b282bb007c0ae40c9803e03220fbc01f03ed09f600f829a8313007c0c4408b803e022a01dc01f007509de00f948c8447007c111414f803e053a004c01f001100fe00f803e84e3007c4de403d803e00f20cec01f0339051e00f814680d7007c0354067803e019a136c01f07f509a600f8ac484c7007c43f425f803e2c120f3c01f03cd097600f8a0084b7007ca844259803e1a8a12bc01f1215094e00f85e684a3007c187424f803e3a42044c01f0111092e00f8e6c8493007c1c8423d803e23fa119c01f0ba9016600f80588463007c37d41ed803e07b2116c01f11f908a600f8714844f007c595421f803e2dfa10ec01f0ef1086600f959a8423007c424420d803e1b2a103c01f17d5081600f8a7683ff007ca2c41fd803e502a03dc01f00f506c600f81b083df007c45041e5803e22520f0c01f1111077600f888a83b3007c43b41d3803e223a0e8c01f1181071600f88b88387007c44641bf803e22aa0dec01f10f106ee00f88b2835b007c45141a1803e22b20bec01f112105de00f88e282db007c452416b803e231a0b2c01f11d1055e00f88c88293007c477413d803e2342099c01f1131047e00f88a881f7007c45840db803e227a06ac01f120d030600f88b4817b007c43e40b9803e220a05bc01f1209023e00f88ae80f3007c4654075803e233a039c01f11a5019600f88f280b7007c46a4055803e225a024c01f1199010e00f8072805f134408f402d8bf21dd200fc003275a003405c8203005a010c00f8065009200bc29d85bf00aa0e3c243814900b600e429d802d003e019403c838f090e052402d800d06f62d9c9ca83b707421b143f18b9b0b5201f202dc065001a116451d8031020e06f41db8dcc80ab01e429d802d00ca007c27b84e302d603541058abe8087003405c80fb005e0124016801f00862f6c0b093b30b0a016c1b580550071016e016801f276614ec032800d223606842ac4043809214ec032800d003e010c1bd805b0016446c523405b840606ea021c02f0092019402183f10179010e00f8511005a)))) (q (q (ReplayFast.packedGroup 6 0x6604c83e9012d0046000801101a20702008c0630002004406a802b007d0046008800100c61204032802b008500462e48063000203f400b80110032039c02880d5007e02445728853101e0d4415a8c6114bd0066a5080630002011402d8a9300320664014919b0dbe1db42ff84b5155e133446b40518b92018c00080fd002e00440cd82c3015201440bb80ef0b8a018c01481a90002121c312816509ae014c05240a98002039c031819b05860cbc3a686e50172203c054806d00520ca426b820880330114531805a8023000400c85c926fa004200cd37d01fa03c403180172942000407a8487003103d6a50800103b503c600080d5009a0252031d4a100c503be05c83e700a1018e00080c8807b002c07e80398b0a005a010c03d0042132ca0a926d0cd6199c03180388043132c33586670d01001e003802080e3001c038400b800e002a074c00703ed039e003811081a7001c13e40d1800e09a2064c00704e10316003814c8187001c0a340c1800e1a62033c00700cd02ee00381868123001c04840b9800e2852046c007011902260038088816f001c11440b5800e5692059c007291502b600393b28143001c102409f800e486a04ec0070ac1026e00381d08133001c5474097800e04f2047c007129101de0038ab680bf001c558405d800e2aaa02cc0071469014600380b6809f001c047404b800e28ba023c007154501160038ab88087001c5884041800e28da01fc007164900f60009562807301ec10940298006005200cc00700e22b1c028812d02c9005600686d924ae00f422a80fd002e005472a83b70381005600b83bb03810026107820b002a006424184d5000e0064105820f002a183c1ff82030002120c103812500f601740fe8029099e00fc00187df0012146475481cd0239002601e806900ba099401c91630f36002201cc007000600f4675842508c200e408e403f803200040fe80050053006400a820315aa2394a8d4009800e002200cc203041600f401f8029000a0034034804f02fe00640b7403f807e0054306827f040600f40fe835d008100fe00a860d04e609fc101820b007a00fc020c005031d00fe1ae82dd0232060c05040158406082c107803d002a00a4020800100ee495c139800504fe49840278b690c2246342f080470f6a072401f81d70aad010601480150406082c107807b043a01040218029002a00145e48c1e8087001c92b82730e4201148e584e70132010a022c00704bd010610e92570416083c02f403b800e1a1a014c00d007a000c36c4015a4ae00a401e90bb000e0054000820f0052005c038803b00570fd40e04015a4ae083c1058203005200ac00a80450082012c8e58cf4809700ac107820b040600a400a80450082059454e800d13a6000c0a24045841e082c101802900560054273821d09ca472c117815e802b00f433a83ff0216495c003807100da07f410e820715aa049447b815f01de030c18d80452396132c13b896104c61ad404181090206058c0d780151281011600384a900e2048c24d8bd304c500ae92b803d217600a600380050406082c00183a90052121c114401b8036001c0158949048202e2015c245048602f200dc007003500a60038071000a0ea40f64017802e00346d440178052005c01e92591cb207041dc90168053000c76a800d1b5204147ec4017802e00f439b4017820e3b5200ac11314c9001e0018015012e03f400380d3000a09aa003c0070056005404b80fd19da094c1f48028802b001c001800d15b2005c02c8014802f005c3638044802b025c07e8014808b3a1c32d4017813e003402281f3013a450404d809f015a003402281f3002e0d64141828504de454c05d8bda802f0b8416f8545002e4b1451e87ef04a603e46728197030604040379137009502b604f809701fa562204fc09701fa003492b81d5002a2b6402c409ba28206cc04bc00d000625da02cc2230055012e0db823d02c231444c340279b92025c6e280fd1ba20edc1d081851b9a371c51d9599043a08c46e98dcb025602d40a9803101a2176c0139155018a193402c87cf0fb21c343bd8741080a0bbc176820308fe0c941658d8500963664898823b03cd02669308004812f025c07e8dd0812f0ecc6e44037810a00da048cb5d01a9022e58081a08067093c0194087896604c2035c193025d007e015801e80b314ac413403787ce00da025c155043900b61f782ce802f03f4045400984a20702002c003005a001411d8009046e08fc00587f5000e005c4d640058012016404a800523961fd40434005801a0164106806b009609640028009007a0562025c20d01220252002c20d00b20254048804b041a002402c806b019200b412c80fd042607a4003817d012a074c35c802b16ca56b400281e50c2a025c04c825b20a20eec72f409988ee2cfc0fd81f4812f166c18d81b90ebe0894a5f871b038618c40a8406b80120c9a02cc02d001208d4035822700b20c9c02d409189124cb40c44059805a08d4035864700e6089c0258481000a0162035c02d047200248e587f5045a0922025c009009601ac04a824b0fea01ca035c04b001201ac0bd81d32396021e244826c80d700b4004823900d6472c3fa822c80d701f4025822700d60264363823280d7089c07e847717521b1c244818880970c940bd820c805b00b4025806b00f9) (ReplayFast.packedGroup 6 0x3c009800101b6001c04a82c30336005c00f82590fd21d1c3ea825901b6002c0618057150608640578054803f005c00980fd001e000406d8007012a0b0c0cd80250186095c07480571605005e00780130002036c00380950586066c005955b0e8e1f5400b80c300ae15ac01f81c2802f001c161819b0016556c3a387d501b609640ec8057010e1f7402a80af0385003e0098001000a003a009c007012a004c00583470e961f1c00f802109ae005c0118a7d0021008e00f80130042135c00b84a9012a001c00583470e8e1f54123819b07ea16142b580ff05c200d424389a28043004c603801f8002001c00980950042002c1a3874d048e008c02b83f5042e2fec00f89c8804700040038013012a008495e800a8043002c123819b123e015c1fa82170b0a244407f801f8b92120470b4017812a000424389d28027001c0cd80130002005c1618094801f03f400740178016015c0f587a70e9e022407e8007068a556c8b6800504b2009412b401381fa000400580c50066005a000c0b10002001c0098089001602541618057000600842448133123200cc1a3806f038e1d340b386f700a5004600880228033041c01040118032007c00891ad1461004600c8029004e01640268005002100a607e8019006e0162008c96f002224a2013c0fb00330064014800501fa005c2c28027002612240454019858a006201bc005007100a6026804e804f01340dd401f806e007c0098007004e067c0118005008203f401486b3002e003415f804d065e36743a683b307822f1200fc027006e012c1f9801e806f009c1fa801e804f001c0118005009e03f400b85850376004c00081a1037a0fc467382c101f5008e0d189890026263c002803c803b0074060800500510076100800301fa0dac1b8801d013e495c059809d016a008c0138029000a03346318e888047115422880eb018e12bc0118bcd000a034c0e0402781ba009a016c241048e002a015c08d090e02da007c0c3002d001e01b8007005a003c015848900ea181c546402b801e001c01b802b00ea152c026848100422a84a8982c880571224007c007033a00b40158037016e01cc026800f155a2acc35d8073175612ac4b7879d22fe2f5c4a5878d140e059c0428a9122760dfc94692a31576347c535402d800e01dc244805e8057001c015806700bd00ae033800707ea01d2003c02b000e17249be80d6800f00dc00380970076013400cc0030041001e0038013006e0174021805b0026001c02e8043003200dc2c28a490f9600b40b58275009100b6009800700ba010c01b860b0032004c003805d008600dc2c28a490f8a1f54015802d0c5e12c414382af05c212042fc8a89150e03b4067404395760694556807315221abc028402b800e004c01b8047008a0174021802b15762ab40398063152100ae00c85530056161452487cb0e860194026818a80cb05ac35b804880bb00dc05b80c9048a154c0b585bd0091011600c8903012e023c022809900ba01dc03781930d5a021435b811507021e443c987970fc21b8c3b587710df201ac05383c9079e4f340ef81e30d06193431640478b920024023806500e6120403c406587ea043403789430902252a023c04700ed00660388018808702f4047894d127e010c4a2405b808a016c3038a92800f001c2e48135001e019401b407187ea024a015c05b00562a4a003c013001e03f401b80472a6a161400b8481000d011e240804680cb121c03881570c0e2a1a01bc1a3136a00dc04a848726fa26ba01bc1a3136a004c4dd800b012a1ad40e9890f032609742c28061024226840f880af136618bc0a0803705c226b489d80bf04aa0a7a031c62f006d010e02185e880a7041c09c40518b86010e13a87ca807f0be401a402b80d61b9c569402585f207c400e4021801a009a00ec0090425004e07e95fd09aa004c01092570039008618686c30cde18dc28294150c31004eafe85050042004c00ec0091ce5004eafe84d524ad003e0098abb00e601dc007894b003a455c503401d80262aec0398077001e252c03080af14d5003e0098abb001e2acc039807707ee03f40d284b9003a134487b401d80ee003c039801315762acc0ae8bf10f421f1c53e8a070972069435d83f715360094548802b06fe039461a8a6b0c6210f400e402b95662bb41ad94c4804b01dc007807300262aec559815d17e21e843e38a7d140e1e743b684b9034a1aec1fb884d109602142cb813b07a21e142e183830a66091461a8a6b0c6200742fb85fb266d004e0d58077001e2acc0158a9b00e61c4450380af14d602dc0078ab3096e01cc037807702ba07ac3cf81130d760fdc88380e301be1e843718769091a213442580ab145a01ac03f80810d9e1d4c01f85830b02004c01283c6807f07ac3cf876924d2165400983c8805703f42678be6801f01cc03b802b14d6496c4a58061157618e4007830d01ed003e0158a6b00ee01cc92d894b00c22aec00782e101fa0a62007d25b12962a6c0158a6b00ee01cc0308abb099600fc070830d001d00fe4a58a9b09822aec039806f297201ec1868e70805704a4322802b2aee0282015c07700562aec094864500e602bc50385990106455c53e894b0f86467411081e92a9500ae094864504f61b0c2659441014647b49dc82fb0b1a17c406c91410ce2253c0ad860f27f1)) (q (ReplayFast.packedGroup 3 0x32c008400f87520042005c007003600b412182e3013500060d1800f002e004c48c830100260004007801f002e24640c089cd012a046c0d3813300161abc0ff80ed0112031401092cd26fe004403691d88043015c062808901da266430b80f306320c14099800b0d5e26946638021055e17d4034824d28421cc439787c7031a4d7c2cb8011138600bc05f40218c2e002c35787f10fd61cbc0da93990b32165c0dc80112692270a00fc001003d005e0008017003f004ca32401780161abc2c2800f002607fc04480170e72004403092cd0346269200bc00b0b0a04cc0a581c3259a0044002855c8027003c8e582ff001f) (q (ReplayFast.packedGroup 2 0x1c001833905fe003c19883330016004c0b9868d002a447423a8008801748d41bc925314ba004a004c0ad048a08f2003c00900020afc0034009802e001400b802b003203f4001801700120a2414180ed0022000405b800b18a9006600180190061005e00180fd00120ff2002c215000900460bc80108027) (ReplayFast.packedGroup 0 0x34000801d01750006006800100fa000c0038a5d000a00541bc40078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33763 : (runProg 6 (evenMask 217) (s33763,get4 s33763 0) p33763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R Z7543 u88 88),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5458,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2104,Z6280,Z2104,Z2104⟩,⟨(R Z2988 u26 26),(R Z6866 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),Z4762,Z7682,(R u15 Z305 15)⟩,⟨(R u90 Z1330 90),Z5704,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6482,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u63 Z3239 63),(R Z7009 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4900,Z7839,(R u79 Z557 79)⟩,⟨(R u90 Z1538 90),Z5853,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6623,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3465,Z7120,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z5211 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1873 38),Z6063,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2756 38),Z6778,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3704,(R Z7381 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4248 u84 84) u124 124),Z7568,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1153,Z5495,Z1153,Z1153⟩,⟨Z2133,Z6342,Z2133,Z2133⟩,⟨(R u127 Z3063 127),Z6890,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z369,Z4801,(R Z7714 u104 104),Z369⟩,⟨Z1375,Z5739,Z1375,Z1375⟩,⟨Z2343,Z6528,Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z7056,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5090,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5870,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6663,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3547,Z7146,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z767 15),(R Z5247 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1927 38),Z6095,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2840 127),(R Z6798 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R Z7446 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4528,Z7630,(R u65 Z127 65)⟩,⟨Z1199,Z5600,Z1199,Z1199⟩,⟨(R u44 Z2152 44),(R Z6379 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3164 127),Z6931,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,Z4846,(R Z7750 u104 104),Z406⟩,⟨Z1412,Z5819,Z1412,Z1412⟩,⟨(R u38 Z2366 38),Z6558,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3292 127),Z7081,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z697,Z5141,Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5992,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6711,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3604,Z7171,Z3604,Z3604⟩⟩,⟨⟨Z960,(R Z5287 u84 84),Z960,Z960⟩,⟨(R u38 Z1943 38),Z6131,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2882,Z6817,Z2882,Z2882⟩,⟨Z3823,(R Z7497 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4684,Z7651,(R u65 Z226 65)⟩,⟨Z1277,Z5655,Z1277,Z1277⟩,⟨(R Z2186 u108 108),Z6416,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3214,Z6972,Z3214,Z3214⟩⟩,⟨⟨(R u12 Z472 12),(R Z4881 u124 124),(R Z7799 u104 104),(R u12 Z472 12)⟩,⟨Z1500,(R Z5835 u124 124),Z1500,Z1500⟩,⟨Z2397,Z6588,Z2397,Z2397⟩,⟨Z3393,Z7101,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z5176 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),Z6031,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u124 124),Z6736,(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R (R Z2695 u84 84) u114 114) u124 124)⟩,⟨Z3644,Z7339,Z3644,Z3644⟩⟩,⟨⟨Z988,(R Z5304 u84 84),Z988,Z988⟩,⟨(R Z2028 u104 104),Z6167,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),Z6837,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3860,(R Z7514 u88 88),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4028,(R (R Z7548 u88 88) u104 104),(R u1 Z7 1)⟩,⟨(R u86 Z1112 86),Z5463,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2110,Z6290,Z2110,Z2110⟩,⟨Z2997,Z6873,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z328 79),(R Z4769 u84 84),Z7686,(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5726,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6492,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u63 Z3247 63),(R Z7016 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z5058 u84 84),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1542,Z5857,Z1542,Z1542⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6631 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3512,Z7125,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z754 79),(R Z5218 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z6070,Z1897,Z1897⟩,⟨(R Z2775 u22 22),Z6783,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3727,Z7396,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4360,Z7578,(R u1 Z40 1)⟩,⟨Z1168,Z5499,Z1168,Z1168⟩,⟨(R u44 Z2137 44),(R Z6354 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3087 44),Z6895,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z376,Z4807,Z7719,Z376⟩,⟨Z1389,Z5743,Z1389,Z1389⟩,⟨Z2348,Z6535,Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z7065,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5100 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1627,Z5947,Z1627,Z1627⟩,⟨(R u49 Z2544 49),Z6671,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3560,Z7151,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5256 u84 84) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1931 38),Z6100,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R Z6804 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,(R Z7461 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,Z4544,Z7635,Z139⟩,⟨(R Z1203 u22 22),Z5605,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2167,(R Z6390 u88 88),Z2167,Z2167⟩,⟨Z3188,(R Z6947 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z434 65),Z4852,Z7755,(R u65 Z434 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5823,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2375,Z6563,Z2375,Z2375⟩,⟨(R u127 Z3299 127),(R Z7085 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z708,Z5145,Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6718,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R Z7309 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5291 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1948 38),Z6139,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2886,(R Z6822 u104 104),Z2886,Z2886⟩,⟨Z3830,(R Z7501 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4704 u124 124),Z7663,(R u65 Z239 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5660,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u44 Z2193 44),Z6444,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3221,Z6979,Z3221,Z3221⟩⟩,⟨⟨Z492,Z4888,Z7812,Z492⟩,⟨Z1516,Z5839,Z1516,Z1516⟩,⟨Z2401,Z6596,Z2401,Z2401⟩,⟨Z3412,Z7107,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z734 15),Z5180,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1817,Z6042,Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6742,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,Z7343,Z3672,Z3672⟩⟩,⟨⟨Z1023,(R (R Z5308 u84 84) u124 124),Z1023,Z1023⟩,⟨(R u38 Z2034 38),(R Z6240 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2952 113),Z6842,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3868,(R Z7519 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4140,(R Z7554 u88 88),(R u1 Z15 1)⟩,⟨(R u86 Z1122 86),Z5485,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2116,Z6302,Z2116,Z2116⟩,⟨(R (R Z3012 u114 114) u124 124),Z6881,(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4776 u84 84),Z7693,(R u79 Z340 79)⟩,⟨Z1344,(R Z5730 u124 124),Z1344,Z1344⟩,⟨Z2318,Z6500,Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R Z7021 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,(R Z5065 u84 84),Z618,Z618⟩,⟨(R u86 Z1546 86),Z5861,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2515 49),(R Z6643 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3521,(R Z7130 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5235 u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1917,(R Z6076 u104 104),Z1917,Z1917⟩,⟨(R (R Z2800 u102 102) u114 114),Z6790,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3737,(R Z7407 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4460,(R Z7590 u104 104),(R u1 Z91 1)⟩,⟨(R Z1180 u88 88),(R Z5504 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,(R Z6363 u88 88),Z2144,Z2144⟩,⟨(R u63 Z3128 63),Z6919,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z380,(R Z4811 u124 124),Z7730,Z380⟩,⟨Z1394,Z5747,Z1394,Z1394⟩,⟨(R u38 Z2356 38),Z6540,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3267 63),Z7069,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z688,(R Z5125 u124 124),Z688,Z688⟩,⟨(R Z1653 u88 88),(R Z5974 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6696,Z2594,Z2594⟩,⟨Z3577,(R Z7156 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R Z810 u76 76),(R Z5262 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1935 38),Z6112,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2859,Z6808,Z2859,Z2859⟩,⟨Z3793,(R Z7471 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4552,Z7641,(R u100 Z174 100)⟩,⟨(R Z1259 u26 26),Z5628,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2171,(R Z6399 u88 88),Z2171,Z2171⟩,⟨Z3197,(R (R Z6952 u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),Z4856,Z7765,(R u65 Z446 65)⟩,⟨Z1465,Z5827,Z1465,Z1465⟩,⟨Z2381,Z6568,Z2381,Z2381⟩,⟨Z3318,(R Z7091 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z715,Z5166,Z715,Z715⟩,⟨Z1765,Z6015,Z1765,Z1765⟩,⟨Z2658,Z6722,Z2658,Z2658⟩,⟨Z3620,Z7322,Z3620,Z3620⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z5296 u84 84) u124 124),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2002,Z6147,Z2002,Z2002⟩,⟨(R (R Z2908 u88 88) u104 104),Z6827,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3843,(R (R Z7505 u88 88) u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4720,(R Z7667 u104 104),(R Z268 u22 22)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5686,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2237 u108 108),Z6455,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3226,Z6988,Z3226,Z3226⟩⟩,⟨⟨Z512,(R Z4892 u124 124),(R Z7820 u104 104),Z512⟩,⟨(R u86 Z1528 86),Z5843,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R Z7111 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),Z5186,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1860 100),Z6051,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2733 113),(R Z6765 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,(R Z7355 u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u86 Z1051 86),(R (R Z5312 u84 84) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2044 38),Z6248,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2958 113),Z6854,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3876,(R (R Z7524 u88 88) u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4176,(R Z7563 u88 88),(R u65 Z27 65)⟩,⟨Z1132,Z5490,Z1132,Z1132⟩,⟨Z2125,Z6312,Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z6886,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4780 u84 84),(R Z7705 u104 104),(R u79 Z346 79)⟩,⟨Z1366,Z5735,Z1366,Z1366⟩,⟨Z2330,Z6519,Z2330,Z2330⟩,⟨(R u127 Z3255 127),Z7034,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5069 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5865,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6651 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,Z7135,Z3536,Z3536⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5243 u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1922 u102 102),Z6088,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6794 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3745,Z7423,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4492,(R Z7612 u104 104),(R u65 Z116 65)⟩,⟨Z1189,(R Z5508 u124 124),Z1189,Z1189⟩,⟨(R u44 Z2148 44),(R (R Z6374 u88 88) u104 104),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3153 127),Z6924,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4838,Z7745,(R (R Z402 u88 88) u104 104)⟩,⟨(R u12 Z1402 12),Z5751,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u38 Z2362 38),Z6547,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3271 63),(R Z7075 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z693,Z5135,Z693,Z693⟩,⟨(R Z1657 u88 88),Z5984,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),Z6704,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3596,Z7162,Z3596,Z3596⟩⟩,⟨⟨Z917,(R (R Z5266 u84 84) u124 124),Z917,Z917⟩,⟨(R u38 Z1939 38),Z6124,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2875,Z6812,Z2875,Z2875⟩,⟨Z3799,(R Z7489 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4660,Z7646,(R u1 Z201 1)⟩,⟨(R u90 Z1265 90),(R Z5648 u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2182,Z6410,Z2182,Z2182⟩,⟨Z3201,(R Z6957 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),Z4877,Z7773,(R u65 Z452 65)⟩,⟨Z1495,Z5831,Z1495,Z1495⟩,⟨Z2390,(R Z6576 u104 104),Z2390,Z2390⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩,⟨⟨Z720,Z5171,Z720,Z720⟩,⟨(R Z1789 u36 36),Z6023,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),Z6727,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3637,Z7332,Z3637,Z3637⟩⟩,⟨⟨Z978,(R Z5300 u84 84),Z978,Z978⟩,⟨Z2022,Z6159,Z2022,Z2022⟩,⟨Z2912,(R Z6832 u104 104),Z2912,Z2912⟩,⟨Z3849,(R Z7510 u88 88),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4753,(R Z7672 u104 104),(R u86 Z287 86)⟩,⟨(R u90 Z1326 90),Z5692,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2243 44),(R Z6466 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3232 63),Z6997,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4896 u124 124),(R Z7829 u104 104),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),Z5849,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6616,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3458,Z7116,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),Z5191,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6056,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2745 113),Z6769,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3691,(R Z7363 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u86 Z1058 86),Z5451,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2055 u36 36),Z6260,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2977,Z6861,Z2977,Z2977⟩,⟨Z3881,(R (R Z7532 u88 88) u104 104),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4000,(R Z7544 u88 88),(R u1 Z4 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5460,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2105,Z6283,Z2105,Z2105⟩,⟨(R Z2989 u26 26),(R Z6867 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4765,Z7683,(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5706,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u44 Z2254 44),Z6486,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3241 63),Z7012,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4901 u124 124),Z7842,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u90 Z1539 90),Z5854,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6624,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3498,(R Z7121 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R Z5214 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1874 38),Z6064,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2765 38),(R Z6779 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3706,(R Z7382 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4320,(R Z7571 u104 104),(R u1 Z36 1)⟩,⟨Z1154,Z5496,Z1154,Z1154⟩,⟨Z2134,Z6344,Z2134,Z2134⟩,⟨(R Z3068 u124 124),Z6891,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z372,Z4802,(R Z7715 u104 104),Z372⟩,⟨Z1376,Z5740,Z1376,Z1376⟩,⟨Z2344,Z6530,Z2344,Z2344⟩,⟨(R u127 Z3260 127),Z7057,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5091,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5871 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6664,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3553,Z7148,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z768 15),(R Z5251 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1928 38),Z6096,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2841 127),(R (R Z6799 u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,Z7450,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4532,Z7632,(R u65 Z128 65)⟩,⟨Z1200,Z5601,Z1200,Z1200⟩,⟨Z2153,(R Z6386 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3165 127),Z6936,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4847 u124 124),(R Z7751 u104 104),(R u1 Z414 1)⟩,⟨(R u12 Z1413 12),Z5820,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2367,Z6559,Z2367,Z2367⟩,⟨(R u127 Z3293 127),(R Z7082 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,Z5142,Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5996,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6712,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z7172,Z3613,Z3613⟩⟩,⟨⟨Z961,(R Z5288 u84 84),Z961,Z961⟩,⟨(R u38 Z1944 38),Z6132,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2883,Z6818,Z2883,Z2883⟩,⟨Z3826,(R Z7498 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4688 u124 124),(R Z7653 u104 104),(R u65 Z227 65)⟩,⟨Z1280,Z5656,Z1280,Z1280⟩,⟨(R Z2188 u108 108),(R Z6424 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3215,Z6974,Z3215,Z3215⟩⟩,⟨⟨Z477,Z4882,(R Z7800 u104 104),Z477⟩,⟨Z1503,Z5836,Z1503,Z1503⟩,⟨(R Z2398 u102 102),Z6591,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3395,Z7103,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),Z5177,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1800 100),Z6032,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,Z6737,Z2700,Z2700⟩,⟨Z3645,Z7340,Z3645,Z3645⟩⟩,⟨⟨Z989,(R (R Z5305 u84 84) u124 124),Z989,Z989⟩,⟨Z2029,Z6168,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6838,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3861,(R (R Z7515 u88 88) u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4036,(R (R Z7549 u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5481,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2112,Z6292,Z2112,Z2112⟩,⟨(R u90 Z2998 90),Z6878,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4771 u84 84),Z7687,(R u79 Z331 79)⟩,⟨(R u90 Z1337 90),Z5727,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6494,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3248 127),(R Z7018 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),(R Z5060 u84 84),(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5858 u124 124),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2509 49),(R Z6632 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3514,Z7126,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z755 79),(R Z5219 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z6071,Z1911,Z1911⟩,⟨(R u86 Z2783 86),Z6784,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3729,Z7397,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4428,Z7582,(R u1 Z42 1)⟩,⟨(R Z1176 u88 88),(R Z5501 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2138 44),(R Z6356 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3091 44),Z6897,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z377,Z4808,Z7727,Z377⟩,⟨Z1390,Z5744,Z1390,Z1390⟩,⟨(R u38 Z2350 38),Z6536,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3264,Z7066,Z3264,Z3264⟩⟩,⟨⟨Z671,Z5101,Z671,Z671⟩,⟨Z1629,Z5954,Z1629,Z1629⟩,⟨(R u49 Z2546 49),Z6672,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R Z7152 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z792 79),(R Z5257 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1932 38),Z6106,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),(R Z6805 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,Z7466,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,(R Z4545 u124 124),(R Z7636 u104 104),Z141⟩,⟨(R Z1205 u22 22),(R Z5606 u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2168,(R Z6394 u88 88),Z2168,Z2168⟩,⟨Z3194,(R Z6948 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z437 65),Z4853,Z7757,(R u65 Z437 65)⟩,⟨Z1447,Z5824,Z1447,Z1447⟩,⟨Z2377,Z6564,Z2377,Z2377⟩,⟨(R u127 Z3300 127),(R Z7086 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z710,(R Z5146 u124 124),Z710,Z710⟩,⟨Z1712,(R Z6004 u104 104),Z1712,Z1712⟩,⟨Z2645,Z6719,Z2645,Z2645⟩,⟨Z3617,(R Z7310 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5292 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1977,Z6140,Z1977,Z1977⟩,⟨Z2896,Z6823,Z2896,Z2896⟩,⟨Z3831,(R Z7502 u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z244,Z4708,Z7664,Z244⟩,⟨(R u90 Z1317 90),(R Z5661 u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2229,Z6446,Z2229,Z2229⟩,⟨Z3222,Z6980,Z3222,Z3222⟩⟩,⟨⟨(R u90 Z495 90),Z4889,Z7813,(R u90 Z495 90)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5840,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6599,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,Z7108,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),(R Z5181 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1847 100),(R Z6046 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2727 113),Z6744,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3675,(R Z7346 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5309 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2038,Z6242,Z2038,Z2038⟩,⟨(R u113 Z2953 113),Z6844,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3873,(R Z7520 u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4148,(R Z7556 u88 88),(R u1 Z18 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5486 u124 124),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2119,Z6306,Z2119,Z2119⟩,⟨Z3018,Z6882,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R Z4777 u84 84),Z7694,(R u79 Z341 79)⟩,⟨Z1345,Z5731,Z1345,Z1345⟩,⟨Z2319,Z6504,Z2319,Z2319⟩,⟨(R u127 Z3252 127),Z7026,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5066 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,(R Z5862 u124 124),Z1553,Z1553⟩,⟨(R u49 Z2518 49),(R Z6644 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3522,Z7131,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z760 15),(R Z5236 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),Z6079,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6791,Z2806,Z2806⟩,⟨Z3738,(R Z7408 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4464 u124 124),Z7594,(R u1 Z92 1)⟩,⟨Z1181,Z5505,Z1181,Z1181⟩,⟨Z2145,(R Z6364 u88 88),Z2145,Z2145⟩,⟨(R u63 Z3140 63),Z6920,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z390,Z4812,Z7731,Z390⟩,⟨Z1399,(R Z5748 u124 124),Z1399,Z1399⟩,⟨(R u38 Z2357 38),(R Z6542 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3268 63),Z7071,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,Z5127,Z689,Z689⟩,⟨(R Z1654 u88 88),(R Z5976 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2597 49),Z6699,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z7157 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5263 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1936 38),(R Z6114 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2870,Z6809,Z2870,Z2870⟩,⟨Z3794,(R Z7472 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4636,Z7642,(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R Z1260 u26 26),(R Z5630 u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2179,Z6402,Z2179,Z2179⟩,⟨Z3198,(R Z6953 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z447 65),(R Z4857 u124 124),Z7766,(R u65 Z447 65)⟩,⟨Z1470,Z5828,Z1470,Z1470⟩,⟨Z2384,Z6571,Z2384,Z2384⟩,⟨Z3320,(R Z7092 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z717,Z5167,Z717,Z717⟩,⟨(R Z1786 u36 36),Z6016,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,Z6723,Z2665,Z2665⟩,⟨Z3632,(R Z7325 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z975,(R Z5297 u84 84),Z975,Z975⟩,⟨Z2015,Z6148,Z2015,Z2015⟩,⟨(R (R Z2909 u88 88) u104 104),Z6828,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3845,(R Z7506 u88 88),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z275,(R Z4724 u124 124),(R Z7669 u104 104),Z275⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5689,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R Z2238 u108 108),Z6456,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3227,Z6993,Z3227,Z3227⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4893,(R Z7821 u104 104),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5844,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6607,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,Z7112,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R Z5188 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6052,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2738 113),Z6766,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7359,Z3686,Z3686⟩⟩,⟨⟨(R u86 Z1052 86),Z5431,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z2045 38),Z6250,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2961,Z6855,Z2961,Z2961⟩,⟨Z3878,(R Z7527 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4184 u124 124),(R Z7564 u88 88),(R u65 Z28 65)⟩,⟨Z1133,Z5491,Z1133,Z1133⟩,⟨Z2128,Z6316,Z2128,Z2128⟩,⟨(R u127 Z3057 127),(R Z6887 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R Z4781 u84 84),Z7708,Z353⟩,⟨Z1369,(R Z5736 u124 124),Z1369,Z1369⟩,⟨Z2338,Z6520,Z2338,Z2338⟩,⟨(R u127 Z3256 127),Z7035,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5070 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5867,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6652 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3540,Z7136,Z3540,Z3540⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5244 u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1923,Z6091,Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z6795 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,Z7424,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4500,(R Z7614 u104 104),(R u65 Z117 65)⟩,⟨Z1190,Z5587,Z1190,Z1190⟩,⟨(R u44 Z2149 44),(R (R Z6375 u88 88) u104 104),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3154 127),(R Z6925 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4842,Z7746,(R (R Z403 u88 88) u104 104)⟩,⟨Z1403,(R Z5752 u124 124),Z1403,Z1403⟩,⟨(R u38 Z2363 38),Z6548,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3272 63),Z7076,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z694,(R Z5136 u124 124),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5988,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6706,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3598,Z7167,Z3598,Z3598⟩⟩,⟨⟨Z922,(R Z5267 u84 84),Z922,Z922⟩,⟨(R u38 Z1940 38),Z6126,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2878,Z6814,Z2878,Z2878⟩,⟨Z3810,(R Z7490 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4668 u124 124),Z7648,(R u1 Z213 1)⟩,⟨(R u90 Z1267 90),(R Z5650 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2183 u108 108),Z6411,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3208,Z6968,Z3208,Z3208⟩⟩,⟨⟨Z455,Z4878,(R Z7779 u104 104),Z455⟩,⟨Z1496,Z5832,Z1496,Z1496⟩,⟨Z2393,Z6579,Z2393,Z2393⟩,⟨Z3357,Z7097,Z3357,Z3357⟩⟩,⟨⟨Z721,Z5172,Z721,Z721⟩,⟨(R u100 Z1796 100),Z6027,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2672 u36 36),Z6729,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3639,Z7333,Z3639,Z3639⟩⟩,⟨⟨Z979,(R (R Z5301 u84 84) u124 124),Z979,Z979⟩,⟨(R Z2024 u104 104),Z6160,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6833,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3854,(R Z7511 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z4756,Z7674,(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1327 90),Z5694,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6467 u104 104),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u63 Z3234 63),Z6998,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4897,(R Z7830 u104 104),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R Z5850 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2454,Z6619,Z2454,Z2454⟩,⟨Z3460,Z7117,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R Z5192 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6058,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2750,(R Z6772 u104 104),Z2750,Z2750⟩,⟨Z3697,(R Z7370 u104 104),Z3697,Z3697⟩⟩,⟨⟨(R u86 Z1059 86),Z5453,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,(R Z6267 u104 104),Z2083,Z2083⟩,⟨Z2982,Z6862,Z2982,Z2982⟩,⟨Z3883,(R Z7538 u88 88),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R Z7545 u88 88),(R u1 Z5 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5461,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2107,Z6286,Z2107,Z2107⟩,⟨(R Z2990 u26 26),(R Z6868 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4766 u124 124),Z7684,(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5707 u124 124),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6487,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u63 Z3242 63),Z7013,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u12 Z579 12),Z4902,Z7852,(R u12 Z579 12)⟩,⟨(R u86 Z1540 86),(R Z5855 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2503 u108 108),Z6627,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3500,Z7122,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),(R Z5215 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1879 38),Z6067,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2767 38),Z6781,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3725,Z7392,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4328,Z7574,(R u1 Z37 1)⟩,⟨Z1155,(R Z5497 u124 124),Z1155,Z1155⟩,⟨Z2135,Z6346,Z2135,Z2135⟩,⟨(R u44 Z3085 44),Z6893,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z374,Z4805,(R Z7716 u104 104),Z374⟩,⟨Z1387,(R Z5741 u124 124),Z1387,Z1387⟩,⟨Z2345,Z6532,Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z7058,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5098,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R Z5872 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6667,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3555,Z7149,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z786 79),(R Z5254 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1929 38),Z6098,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),(R Z6802 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,Z7451,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4536,Z7633,(R u65 Z129 65)⟩,⟨Z1201,Z5603,Z1201,Z1201⟩,⟨Z2155,(R Z6387 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R Z6939 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4848,(R Z7752 u104 104),(R u1 Z415 1)⟩,⟨(R u12 Z1414 12),(R Z5821 u124 124),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u38 Z2368 38),Z6560,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3294 127),(R Z7083 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,Z5143,Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5999,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6713,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,Z7297,Z3614,Z3614⟩⟩,⟨⟨Z962,(R Z5289 u84 84),Z962,Z962⟩,⟨(R u38 Z1945 38),Z6135,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2884,Z6819,Z2884,Z2884⟩,⟨Z3827,(R Z7499 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4692,Z7656,(R u65 Z233 65)⟩,⟨(R Z1287 u81 81),Z5658,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨Z3217,(R Z6975 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R Z484 u26 26),Z4883,(R Z7801 u104 104),(R Z484 u26 26)⟩,⟨Z1504,(R Z5837 u124 124),Z1504,Z1504⟩,⟨(R Z2399 u102 102),Z6592,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3397,Z7105,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),Z5178,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1801 100),Z6038,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2706 49),Z6738,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,Z7341,Z3647,Z3647⟩⟩,⟨⟨Z990,(R Z5306 u84 84),Z990,Z990⟩,⟨(R u38 Z2032 38),Z6234,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2946 113),Z6840,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3864,(R Z7516 u88 88),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4040,(R (R Z7550 u88 88) u104 104),(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5483,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2113,(R Z6294 u88 88),Z2113,Z2113⟩,⟨(R u90 Z3001 90),Z6879,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4772 u84 84),Z7689,(R u79 Z334 79)⟩,⟨Z1341,Z5728,Z1341,Z1341⟩,⟨Z2295,Z6495,Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z7019 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z5061 u84 84),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5859,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2511 49),(R Z6639 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3517,Z7127,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5220 u84 84) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,Z6072,Z1912,Z1912⟩,⟨(R u86 Z2788 86),Z6787,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3733,(R Z7399 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4444,Z7584,(R u1 Z44 1)⟩,⟨(R Z1177 u88 88),Z5502,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2139 44),(R Z6358 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3093,Z6899,Z3093,Z3093⟩⟩,⟨⟨Z378,Z4809,Z7728,Z378⟩,⟨Z1392,(R Z5745 u124 124),Z1392,Z1392⟩,⟨Z2351,Z6538,Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7067,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,Z5116,Z676,Z676⟩,⟨Z1630,Z5959,Z1630,Z1630⟩,⟨(R u49 Z2547 49),Z6692,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R Z7154 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z793 79),(R Z5260 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1933 38),Z6108,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),Z6806,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3771,(R Z7468 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4547 u124 124),Z7639,(R u12 Z158 12)⟩,⟨Z1235,Z5607,Z1235,Z1235⟩,⟨Z2169,(R Z6396 u88 88),Z2169,Z2169⟩,⟨Z3195,(R Z6949 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z440 65),Z4854,Z7758,(R u65 Z440 65)⟩,⟨Z1452,Z5825,Z1452,Z1452⟩,⟨Z2378,Z6566,Z2378,Z2378⟩,⟨(R Z3316 u124 124),(R Z7087 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z712,Z5147,Z712,Z712⟩,⟨(R Z1736 u36 36),Z6007,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2647,Z6720,Z2647,Z2647⟩,⟨Z3618,(R (R Z7313 u88 88) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5294 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1978,(R Z6143 u104 104),Z1978,Z1978⟩,⟨(R Z2906 u104 104),Z6825,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3832,(R Z7503 u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z247,(R Z4715 u124 124),Z7665,Z247⟩,⟨(R u90 Z1318 90),Z5662,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2235,Z6450,Z2235,Z2235⟩,⟨Z3224,Z6981,Z3224,Z3224⟩⟩,⟨⟨(R u90 Z504 90),Z4890,Z7816,(R u90 Z504 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5841 u124 124),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,Z7109,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z739 15),Z5183,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1848 100),(R Z6048 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2731 113),Z6746,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3680,Z7349,Z3680,Z3680⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z5310 u84 84) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,Z6244,Z2039,Z2039⟩,⟨(R u113 Z2955 113),Z6846,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3874,(R Z7521 u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4168,(R Z7561 u88 88),(R u65 Z24 65)⟩,⟨Z1129,Z5487,Z1129,Z1129⟩,⟨Z2121,Z6310,Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z6883,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4778 u84 84),Z7695,(R u79 Z343 79)⟩,⟨Z1362,Z5732,Z1362,Z1362⟩,⟨Z2326,(R Z6506 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z7031,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5067 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5863,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6647 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,Z7133,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R Z5239 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),Z6080,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z6792,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3739,(R Z7410 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4468,Z7596,(R u1 Z104 1)⟩,⟨Z1187,(R Z5506 u124 124),Z1187,Z1187⟩,⟨Z2146,(R Z6368 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3151 127),Z6921,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4827,(R Z7741 u104 104),(R Z400 u88 88)⟩,⟨(R u12 Z1400 12),Z5749,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2358,(R Z6543 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z7072,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,Z5131,Z690,Z690⟩,⟨Z1655,Z5980,Z1655,Z1655⟩,⟨(R u49 Z2598 49),Z6700,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,Z7159,Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5264 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1937 38),Z6120,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2871,Z6810,Z2871,Z2871⟩,⟨Z3795,(R Z7473 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z194,(R Z4644 u124 124),Z7644,Z194⟩,⟨(R u90 Z1262 90),Z5631,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2180,Z6404,Z2180,Z2180⟩,⟨Z3199,(R Z6955 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z449 65),Z4858,Z7767,(R u65 Z449 65)⟩,⟨Z1471,Z5829,Z1471,Z1471⟩,⟨Z2386,Z6572,Z2386,Z2386⟩,⟨Z3324,(R Z7093 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z718,Z5168,Z718,Z718⟩,⟨(R Z1787 u36 36),Z6019,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6724 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,Z7330,Z3633,Z3633⟩⟩,⟨⟨Z976,(R Z5298 u84 84),Z976,Z976⟩,⟨Z2016,Z6155,Z2016,Z2016⟩,⟨(R (R Z2910 u88 88) u104 104),Z6829,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3847,(R Z7508 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z4732 u124 124),(R Z7670 u104 104),(R u86 Z276 86)⟩,⟨(R u90 Z1324 90),Z5690,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2240 u108 108),Z6460,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3228,(R Z6994 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4894,(R Z7827 u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u90 Z1532 90),Z5847,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6608,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3455,Z7114,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z744 79),Z5189,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6054,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2743 113),Z6767,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3689,Z7360,Z3689,Z3689⟩⟩,⟨⟨(R u86 Z1053 86),Z5443,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z2046 38),Z6255,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2965,Z6857,Z2965,Z2965⟩,⟨Z3879,(R Z7529 u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4188,(R Z7565 u88 88),(R u65 Z30 65)⟩,⟨Z1136,(R Z5492 u124 124),Z1136,Z1136⟩,⟨Z2130,(R Z6324 u104 104),Z2130,Z2130⟩,⟨(R u127 Z3061 127),Z6888,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z365,(R (R Z4782 u84 84) u124 124),Z7709,Z365⟩,⟨Z1370,Z5737,Z1370,Z1370⟩,⟨Z2339,Z6526,Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7036,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5071 u84 84) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5868 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6659,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3542,Z7143,Z3542,Z3542⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5245 u84 84) u124 124),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1925 38),Z6092,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2834 127),(R Z6796 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7427 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4508 u124 124),(R Z7615 u104 104),(R u65 Z118 65)⟩,⟨Z1191,Z5595,Z1191,Z1191⟩,⟨(R u44 Z2150 44),(R (R Z6376 u88 88) u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3162 127),Z6929,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4843,Z7747,(R (R Z404 u88 88) u104 104)⟩,⟨(R u12 Z1404 12),Z5817,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2364,Z6555,Z2364,Z2364⟩,⟨(R u63 Z3273 63),Z7078,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z695,Z5137,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5990,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6707,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3602,Z7168,Z3602,Z3602⟩⟩,⟨⟨Z940,(R Z5285 u84 84),Z940,Z940⟩,⟨(R u38 Z1941 38),Z6128,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2880,Z6815,Z2880,Z2880⟩,⟨Z3813,(R Z7493 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4676,Z7649,(R u65 Z221 65)⟩,⟨(R u90 Z1268 90),Z5651,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2184 u108 108),Z6412,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3209,Z6970,Z3209,Z3209⟩⟩,⟨⟨Z459,Z4879,Z7792,Z459⟩,⟨Z1497,(R Z5833 u124 124),Z1497,Z1497⟩,⟨(R Z2395 u102 102),Z6580,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3373,Z7099,Z3373,Z3373⟩⟩,⟨⟨Z722,Z5174,Z722,Z722⟩,⟨(R u100 Z1797 100),Z6028,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2673 u36 36),Z6730,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3641,Z7335,Z3641,Z3641⟩⟩,⟨⟨Z980,(R Z5302 u84 84),Z980,Z980⟩,⟨(R Z2025 u104 104),Z6163,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),Z6835,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3858,(R Z7512 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z300,Z4757,Z7676,Z300⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5701,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u44 Z2248 44),Z6470,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3235 63),Z6999,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4898,(R Z7831 u104 104),(R u79 Z555 79)⟩,⟨Z1536,Z5851,Z1536,Z1536⟩,⟨(R u44 Z2465 44),Z6620,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3463,Z7118,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z748 79),(R Z5209 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6060,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2753,Z6775,Z2753,Z2753⟩,⟨Z3699,Z7375,Z3699,Z3699⟩⟩,⟨⟨Z1064,Z5456,Z1064,Z1064⟩,⟨Z2084,(R Z6268 u104 104),Z2084,Z2084⟩,⟨Z2986,(R Z6863 u104 104),Z2986,Z2986⟩,⟨Z3884,(R (R Z7539 u88 88) u104 104),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R (R Z7546 u88 88) u104 104),(R u1 Z6 1)⟩,⟨(R u86 Z1110 86),(R Z5462 u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2108,Z6288,Z2108,Z2108⟩,⟨(R Z2991 u26 26),Z6872,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4767,Z7685,(R u15 Z320 15)⟩,⟨(R u90 Z1333 90),Z5725,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6490,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u63 Z3244 63),Z7014,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4903 u124 124),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u86 Z1541 86),Z5856,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2504 u104 104),Z6628,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3501,Z7124,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z753 79),(R Z5216 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z6068,Z1885,Z1885⟩,⟨(R u38 Z2770 38),Z6782,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3726,Z7395,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4356,Z7577,(R u1 Z39 1)⟩,⟨Z1167,Z5498,Z1167,Z1167⟩,⟨Z2136,(R Z6350 u88 88),Z2136,Z2136⟩,⟨Z3086,(R Z6894 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z375,Z4806,(R Z7717 u104 104),Z375⟩,⟨Z1388,Z5742,Z1388,Z1388⟩,⟨Z2347,Z6534,Z2347,Z2347⟩,⟨(R u127 Z3262 127),(R Z7061 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5099,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1617,Z5891,Z1617,Z1617⟩,⟨(R u49 Z2543 49),Z6668,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3557,Z7150,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z787 79),(R Z5255 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1930 38),Z6099,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),(R Z6803 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,Z7452,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4540,Z7634,(R u65 Z130 65)⟩,⟨Z1202,Z5604,Z1202,Z1202⟩,⟨Z2156,(R Z6388 u88 88),Z2156,Z2156⟩,⟨Z3177,Z6944,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),Z4851,(R Z7753 u104 104),(R u1 Z426 1)⟩,⟨(R u90 Z1421 90),Z5822,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2371,Z6562,Z2371,Z2371⟩,⟨(R u127 Z3298 127),(R Z7084 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z706,Z5144,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6000,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6716,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7308 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z963,(R (R Z5290 u84 84) u124 124),Z963,Z963⟩,⟨(R u38 Z1946 38),Z6136,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2885,Z6821,Z2885,Z2885⟩,⟨Z3829,(R Z7500 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4696,(R Z7660 u104 104),(R u65 Z238 65)⟩,⟨(R u90 Z1315 90),Z5659,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2191 44),Z6442,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3220,Z6978,Z3220,Z3220⟩⟩,⟨⟨(R u90 Z491 90),Z4886,Z7805,(R u90 Z491 90)⟩,⟨Z1510,Z5838,Z1510,Z1510⟩,⟨(R Z2400 u102 102),Z6595,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3399,Z7106,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z732 15),Z5179,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z6040,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z6741 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3670,Z7342,Z3670,Z3670⟩⟩,⟨⟨(R Z991 u18 18),(R Z5307 u84 84),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u38 Z2033 38),(R Z6238 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2947 113),(R Z6841 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3866,(R Z7518 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4044 u124 124),(R (R Z7551 u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5484,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2115,Z6298,Z2115,Z2115⟩,⟨(R u90 Z3010 90),Z6880,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4773 u84 84),(R Z7690 u104 104),(R u79 Z335 79)⟩,⟨Z1343,Z5729,Z1343,Z1343⟩,⟨Z2300,Z6496,Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R Z7020 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u12 Z586 12),(R Z5062 u84 84),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u90 Z1545 90),(R Z5860 u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2514 49),(R Z6640 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3519,Z7129,Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z5221 u84 84),Z758,Z758⟩,⟨Z1913,(R Z6075 u104 104),Z1913,Z1913⟩,⟨(R u86 Z2794 86),Z6789,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3735,(R (R Z7404 u88 88) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4456,Z7587,Z88⟩,⟨(R Z1179 u88 88),Z5503,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2140 44),(R Z6362 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3127 63),Z6900,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z379,Z4810,Z7729,Z379⟩,⟨Z1393,Z5746,Z1393,Z1393⟩,⟨Z2352,Z6539,Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z7068 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z682,Z5124,Z682,Z682⟩,⟨Z1631,Z5968,Z1631,Z1631⟩,⟨(R u49 Z2549 49),Z6695,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R Z7155 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z794 79),(R Z5261 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1934 38),Z6110,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,Z6807,Z2855,Z2855⟩,⟨Z3774,(R Z7470 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4548 u124 124),Z7640,(R Z164 u36 36)⟩,⟨(R Z1257 u26 26),Z5627,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2170,(R Z6398 u88 88),Z2170,Z2170⟩,⟨Z3196,(R Z6951 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z441 65),Z4855,Z7764,(R u65 Z441 65)⟩,⟨Z1464,(R Z5826 u124 124),Z1464,Z1464⟩,⟨Z2380,Z6567,Z2380,Z2380⟩,⟨Z3317,(R (R Z7088 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z714,Z5165,Z714,Z714⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z6008,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨Z2652,Z6721,Z2652,Z2652⟩,⟨Z3619,(R Z7317 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5295 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2001,(R Z6144 u104 104),Z2001,Z2001⟩,⟨(R Z2907 u88 88),Z6826,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3842,(R Z7504 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4716 u124 124),Z7666,(R u38 Z262 38)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5683,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2236 u108 108),Z6454,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3225,(R Z6985 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4891,(R Z7819 u104 104),(R (R Z507 u66 66) u76 76)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5842,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6603 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,Z7110,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),(R Z5185 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1854 100),Z6050,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2732 113),Z6747,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3682,Z7354,Z3682,Z3682⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5311 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2040,Z6246,Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z6847,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3875,(R Z7523 u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4172,(R Z7562 u88 88),(R u65 Z25 65)⟩,⟨Z1130,Z5488,Z1130,Z1130⟩,⟨Z2122,Z6311,Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z6885,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4779 u84 84),Z7701,(R u79 Z344 79)⟩,⟨Z1364,Z5734,Z1364,Z1364⟩,⟨Z2329,(R Z6507 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z7032,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5068 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5864 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6648 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,Z7134,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z762 15),(R Z5240 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),Z6087,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6793 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3741,Z7422,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4472,(R Z7598 u104 104),(R u65 Z115 65)⟩,⟨Z1188,Z5507,Z1188,Z1188⟩,⟨(R u44 Z2147 44),(R Z6372 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3152 127),Z6922,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4836 u124 124),Z7744,(R Z401 u104 104)⟩,⟨Z1401,(R Z5750 u124 124),Z1401,Z1401⟩,⟨(R u38 Z2359 38),(R Z6544 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3270 63),Z7074,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z691,Z5134,Z691,Z691⟩,⟨(R Z1656 u88 88),Z5982,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z6703,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7161,Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5265 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1938 38),Z6122,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2872,(R Z6811 u104 104),Z2872,Z2872⟩,⟨Z3797,Z7486,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4652,(R Z7645 u104 104),(R u1 Z200 1)⟩,⟨(R u90 Z1264 90),Z5643,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2181,Z6406,Z2181,Z2181⟩,⟨Z3200,(R Z6956 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z450 65),Z4876,Z7768,(R u65 Z450 65)⟩,⟨Z1494,(R Z5830 u124 124),Z1494,Z1494⟩,⟨Z2387,(R Z6575 u104 104),Z2387,Z2387⟩,⟨Z3327,(R Z7094 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z719,(R Z5170 u124 124),Z719,Z719⟩,⟨(R Z1788 u36 36),Z6020,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),Z6725,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,Z7331,Z3635,Z3635⟩⟩,⟨⟨Z977,(R Z5299 u84 84),Z977,Z977⟩,⟨Z2019,Z6156,Z2019,Z2019⟩,⟨(R (R Z2911 u88 88) u104 104),Z6830,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3848,(R Z7509 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z4751 u84 84),(R Z7671 u104 104),(R u86 Z281 86)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5691 u124 124),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨Z3229,Z6995,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z531 15),Z4895,(R Z7828 u104 104),(R u15 Z531 15)⟩,⟨(R u90 Z1533 90),(R Z5848 u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6615,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,Z7115,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R Z5190 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6055,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2744 113),Z6768,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3690,Z7361,Z3690,Z3690⟩⟩,⟨⟨(R u86 Z1057 86),Z5450,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2050,Z6256,Z2050,Z2050⟩,⟨Z2971,Z6860,Z2971,Z2971⟩,⟨Z3880,(R Z7530 u88 88),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4212 u84 84),(R Z7566 u88 88),(R u65 Z32 65)⟩,⟨Z1141,Z5493,Z1141,Z1141⟩,⟨Z2131,Z6336,Z2131,Z2131⟩,⟨(R u127 Z3062 127),Z6889,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z366,(R Z4783 u84 84),Z7710,Z366⟩,⟨Z1371,Z5738,Z1371,Z1371⟩,⟨Z2342,Z6527,Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R Z7054 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5072 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5869 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6660,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3546,(R Z7145 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z766 15),(R Z5246 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1926 38),Z6094,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2837 127),(R Z6797 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,Z7445,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4524,(R Z7617 u104 104),(R u65 Z126 65)⟩,⟨Z1192,(R Z5596 u124 124),Z1192,Z1192⟩,⟨(R u44 Z2151 44),(R Z6378 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3163 127),Z6930,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4845,(R Z7748 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u12 Z1411 12),Z5818,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u38 Z2365 38),Z6556,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3274 63),Z7080,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z696,Z5140,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5991,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6710,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3603,Z7170,Z3603,Z3603⟩⟩,⟨⟨Z941,(R Z5286 u84 84),Z941,Z941⟩,⟨(R u38 Z1942 38),Z6130,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2881,Z6816,Z2881,Z2881⟩,⟨Z3814,(R (R Z7494 u88 88) u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4680,Z7650,(R u65 Z225 65)⟩,⟨(R u90 Z1271 90),(R Z5652 u124 124),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2185 u108 108),Z6415,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3211,Z6971,Z3211,Z3211⟩⟩,⟨⟨Z466,Z4880,(R Z7797 u104 104),Z466⟩,⟨Z1499,Z5834,Z1499,Z1499⟩,⟨(R Z2396 u102 102),Z6587,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3392,(R Z7100 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z723,Z5175,Z723,Z723⟩,⟨(R u100 Z1798 100),Z6030,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2679 100),(R Z6734 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3642,(R Z7336 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z987,(R Z5303 u84 84),Z987,Z987⟩,⟨(R Z2027 u104 104),Z6164,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),Z6836,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3859,(R Z7513 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4761,Z7677,(R u15 Z302 15)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5703 u124 124),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6472,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3238 63),Z7000,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4899 u124 124),(R Z7832 u104 104),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5852 u124 124),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2478,Z6622,Z2478,Z2478⟩,⟨Z3464,Z7119,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z749 79),(R Z5210 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨Z2755,Z6776,Z2755,Z2755⟩,⟨Z3703,(R Z7380 u104 104),Z3703,Z3703⟩⟩,⟨⟨(R Z1075 u81 81),Z5457,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2096,Z6272,Z2096,Z2096⟩,⟨(R Z2987 u26 26),(R Z6865 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3885,(R Z7542 u88 88),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33763 ok33763)
