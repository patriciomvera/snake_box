import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s31998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450803758) (lf 57349) (lf 57349)) (node (lf 96218878664843) (lf 123153356161048) (lf 96218878664843) (lf 96218878664843)) (node (lf 1761367) (lf 9298167932724164952142) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 891794094777827348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1138699) (lf 116559172272212) (lf 1138699) (lf 1138699)) (node (lf 1089973376418857106) (lf 9298140883638609985564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135030266232471708) (lf 1098959680724262932) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3178789) (lf 8707755005684329529380) (lf 3178789) (lf 3178789))) (node (node (lf 5570453523) (lf 783705504831881232) (lf 5570453523) (lf 5570453523)) (node (lf 118211393151111) (lf 1008901980485500974) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 7453151213295266594824) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 1099008059235991600) (lf 3490133) (lf 3490133))) (node (node (lf 10537361549) (lf 1134992876326060056) (lf 10537361549) (lf 10537361549)) (node (lf 6510207049) (lf 131949449314358) (lf 6510207049) (lf 6510207049)) (node (lf 7584194665) (lf 7305649320498383061004) (lf 7584194665) (lf 7584194665)) (lf 1080971122617221136))) (node (node (node (lf 1335435) (lf 116559171977270) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 783712100693688348) (lf 26941055082509) (lf 26941055082509)) (node (lf 1835220) (lf 8855446079352376918102) (lf 1835220) (lf 1835220)) (node (lf 16980549853) (lf 8560172037099036901396) (lf 16980549853) (lf 16980549853))) (node (node (lf 1155085) (lf 123156242038880) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957909034) (lf 927836086473244716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 876647) (lf 127550328922160) (lf 876647) (lf 876647)) (node (lf 3506479) (lf 801734195516145706) (lf 3506479) (lf 3506479))) (node (node (lf 117108525670547) (lf 79172890705936) (lf 117108525670547) (lf 117108525670547)) (node (lf 1663051) (lf 95665565270062) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 765686706665242632) (lf 8255283307) (lf 8255283307)) (node (lf 3309923) (lf 7748542345840383574084) (lf 3309923) (lf 3309923))) (node (node (lf 1269911) (lf 963865983540641816) (lf 1269911) (lf 1269911)) (node (lf 12396716473472877395984) (lf 1008908579166224442) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16443662547) (lf 891789696731316236) (lf 16443662547) (lf 16443662547)) (lf 113260637044760))) (node (node (node (lf 10000343173) (lf 1080966172667043898) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 85769960472604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224371956382669815962) (lf 738665112055087112) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 747687701318516772) (lf 8658067569) (lf 8658067569))) (node (node (lf 774704907479523460) (lf 927820693310210064) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2072749) (lf 963864884029227052) (lf 2072749) (lf 2072749)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 9002893906963499352106) (lf 3391803) (lf 3391803))) (node (node (lf 18143619751945) (lf 8265069165716397735952) (lf 18143619751945) (lf 18143619751945)) (node (lf 6241738821) (lf 9298140893534214635566) (lf 6241738821) (lf 6241738821)) (node (lf 68727060930605) (lf 8560090965708674318344) (lf 68727060930605) (lf 68727060930605)) (node (lf 3219847) (lf 8707908146763358076998) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 1008908577555300376) (lf 1368227) (lf 1368227)) (node (lf 133605092909203) (lf 1135023662652096584) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 7748542315054057996300) (lf 139104664461525) (lf 139104664461525)) (lf 783715955829489692))) (node (node (node (lf 13355786375) (lf 138546787188771) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365777) (lf 7822347314543632957468) (lf 26941189365777) (lf 26941189365777)) (node (lf 6241820701) (lf 891789698409218060) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 945846087204601892) (lf 3326217) (lf 3326217))) (node (node (lf 1187857) (lf 8264843985735028801552) (lf 1187857) (lf 1187857)) (node (lf 5704851525) (lf 8855401020266358947884) (lf 5704851525) (lf 5704851525)) (node (lf 15638241445) (lf 1099008059235991647) (lf 15638241445) (lf 15638241445)) (node (lf 3293511) (lf 990899676335603760) (lf 3293511) (lf 3293511))) (node (node (lf 14698111123) (lf 981863891657768976) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 138546787188790) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999)) (lf 878287698908119056)) (node (node (lf 15637733541) (lf 1080977167783411736) (lf 15637733541) (lf 15637733541)) (node (lf 12544308438262509879316) (lf 7896161339924160348238) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756623476) (lf 7748371182666264117268) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 783720904101576748)))) (node (node (node (node (lf 155659) (lf 927848737299611694) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 138546787581976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16577650899) (lf 8265105231896812109908) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227619436) (lf 1044916484390125588) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 2885902347) (lf 1008923975214694486) (lf 2885902347) (lf 2885902347)) (node (lf 7852040213) (lf 1080949680529866780) (lf 7852040213) (lf 7852040213)) (node (lf 778327) (lf 945846088077295652) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 8707854084876131860516) (lf 3326245) (lf 3326245))) (node (node (lf 14161191059) (lf 8264925050528321617936) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575395639430) (lf 837765193034842158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 9002677715489687502856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359067) (lf 8560181060790966075442) (lf 3359067) (lf 3359067))) (node (node (lf 121506572181645) (lf 94562832187416) (lf 121506572181645) (lf 121506572181645)) (node (lf 6510206993) (lf 1008908577555415098) (lf 6510206993) (lf 6510206993)) (node (lf 8657969201) (lf 8707601870102859120652) (lf 8657969201) (lf 8657969201)) (lf 1135014318145765392))) (node (node (node (lf 7158066364012550996100) (lf 123158389325878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 7822203199355556839452) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 104576584825608357357895706) (lf 9298239994716249522262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 8707754996888236507156) (lf 1056887) (lf 1056887))) (node (node (lf 3020136461) (lf 131952335061104) (lf 3020136461) (lf 3020136461)) (node (lf 12550824091) (lf 1080958476085542956) (lf 12550824091) (lf 12550824091)) (node (lf 1925349) (lf 1098976173398679602) (lf 1925349) (lf 1925349)) (node (lf 3326257) (lf 1044928579018031146) (lf 3326257) (lf 3326257))) (node (node (lf 116558702747794) (lf 8043618164838932889616) (lf 116558702747794) (lf 116558702747794)) (node (lf 99740291233317385788735498) (lf 8265069182209072152622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 8560054936911655288840) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 8117513256112264724548) (lf 3342697) (lf 3342697))) (node (node (lf 122056126677134) (lf 95665565057048) (lf 122056126677134) (lf 122056126677134)) (node (lf 102158438020456222141603906) (lf 1135009369001230394) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 1062926485121531916) (lf 16846315731) (lf 16846315731)) (lf 117658683621400))) (node (node (node (lf 11074117765) (lf 113260637044808) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 8264979100320919928860) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332555816989) (lf 882780300131205128) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 7231889378995314442276) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301739535) (lf 1008885487810838544) (lf 5301739535) (lf 5301739535)) (node (lf 516151) (lf 94566053642284) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1044946171204460618) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 9002920928561263624234) (lf 3522875) (lf 3522875))) (node (node (lf 1261025489527685128) (lf 7896161305839299887120) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 6241738765) (lf 1080959576134516782) (lf 6241738765) (lf 6241738765)) (node (lf 110016824881924623630630956) (lf 8707745983091911983112) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3441021) (lf 8707854105766852788298) (lf 3441021) (lf 3441021))) (node (node (lf 10773348923200854310916) (lf 113254932742168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929206032956583854226) (lf 117655797940296) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 134706416615636) (lf 9002956940865608237068) (lf 134706416615636) (lf 134706416615636)) (lf 89620667236380))) (node (node (node (lf 13355901063) (lf 1008919577168183374) (lf 13355901063) (lf 13355901063)) (node (lf 1369121227842879504) (lf 8855364982673246896156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709890978005) (lf 1044912086343999500) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424537) (lf 1098968476816900132) (lf 3424537) (lf 3424537))) (node (node (lf 1140957193) (lf 6420241635954756255760) (lf 1140957193) (lf 1140957193)) (node (lf 125358554259650) (lf 8855446056262632734764) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443547845) (lf 7231754255613330292744) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 1044943972181000240) (lf 3211601) (lf 3211601))) (node (node (lf 8043618171440365453450) (lf 1080943083460100112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113813078204559) (lf 113257751363638) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 7231790286609372577804) (lf 16175194347) (lf 16175194347)) (lf 89619861782544)) (node (node (lf 1351817) (lf 1008922871206674456) (lf 1351817) (lf 1351817)) (node (lf 16443416787) (lf 954876378753957966) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 9002749779680795328532) (lf 2056315) (lf 2056315)) (lf 878304193461829676)))) (node (node (node (node (lf 1204357) (lf 95668451344430) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 774704902646890524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16577650839) (lf 8855446078252865290324) (lf 16577650839) (lf 16577650839)) (node (lf 14020102025498824900700) (lf 7305712375291212873748) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 11476770955) (lf 1008926174237950042) (lf 11476770955) (lf 11476770955)) (node (lf 169332575600660) (lf 6862972516317008347180) (lf 169332575600660) (lf 169332575600660)) (node (lf 1827031) (lf 1098968476817285156) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 882796790993518630) (lf 3309863) (lf 3309863))) (node (node (lf 14161240211) (lf 837748699420868624) (lf 14161240211) (lf 14161240211)) (node (lf 40136939708425) (lf 8264979110216524578862) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 7231862342004387381256) (lf 66528037642313) (lf 66528037642313)) (node (lf 3318163) (lf 8707854092572713254962) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 1080958476085461016) (lf 270363) (lf 270363)) (node (lf 598033) (lf 8265069188806141919290) (lf 598033) (lf 598033)) (node (lf 16175186156) (lf 765688905688498188) (lf 16175186156) (lf 16175186156)) (lf 107213926793240))) (node (node (node (lf 2483101701) (lf 138551552344118) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 8855220867485170778140) (lf 95119232770189) (lf 95119232770189)) (node (lf 138003542139083) (lf 1080983765390327898) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 8707773011286746021908) (lf 974943) (lf 974943))) (node (node (lf 86321394720901) (lf 138549404860536) (lf 86321394720901) (lf 86321394720901)) (node (lf 138001260044443) (lf 7822257251347178405932) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 990899676537126980) (lf 1925351) (lf 1925351)) (node (lf 3506485) (lf 7748434245155675324458) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 9297996761853464100880) (lf 1237015) (lf 1237015)) (node (lf 981897982089117834) (lf 8265096203806836424750) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 882780298319101960) (lf 16040943819) (lf 16040943819)) (node (lf 3252619) (lf 9003002007648207601732) (lf 3252619) (lf 3252619))) (node (node (lf 2214797329) (lf 116553870131224) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222074355730) (lf 1080977167783411784) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 9002812825677532119052) (lf 2007157) (lf 2007157)) (lf 123158389325848))) (node (node (node (lf 13221798021) (lf 119857706909768) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 927827290380369948) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241869853) (lf 1044909887320743944) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 8117333094534983532580) (lf 3219847) (lf 3219847))) (node (node (lf 11745239183) (lf 6346382602065745772560) (lf 11745239183) (lf 11745239183)) (node (lf 581699) (lf 8855364991469339918380) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1044950569250971730) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 9003074050948594499626) (lf 3195205) (lf 3195205))) (node (node (lf 3959660571) (lf 9298113855443775946768) (lf 3959660571) (lf 3959660571)) (node (lf 565261) (lf 1008908577555300406) (lf 565261) (lf 565261)) (node (lf 132507057823917) (lf 8707754990291166740488) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359103) (lf 9003002015344788996178) (lf 3359103) (lf 3359103))) (node (node (lf 1026915284114751620) (lf 123151745351704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 64327135158341) (lf 119854821228616) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 9003056020057410568204) (lf 8121147479) (lf 8121147479)) (lf 954870333855924252))) (node (node (node (lf 40133852274697) (lf 113260637388878) (lf 40133852274697) (lf 40133852274697)) (node (lf 1369155862660481040) (lf 954848890963263516) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 121510733455517) (lf 738671709124853780) (lf 121510733455517) (lf 121510733455517)) (node (lf 3391773) (lf 8707664933691781955620) (lf 3391773) (lf 3391773))) (node (node (lf 79724123619464) (lf 7600833256674315042832) (lf 79724123619464) (lf 79724123619464)) (node (lf 1026937276495052932) (lf 9298239971626505338924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 9002641686692668473352) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 1062960569982206000) (lf 3342673) (lf 3342673))) (node (node (lf 10477894764999764770828) (lf 783712100156669976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 999912930287337614) (lf 1080981565829988406) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 8117234002149041668108) (lf 16040943823) (lf 16040943823)) (lf 927831143100301328)) (node (node (lf 127554490237064) (lf 1080981565829988376) (lf 127554490237064) (lf 127554490237064)) (node (lf 16443482325) (lf 963883578008715342) (lf 16443482325) (lf 16443482325)) (node (lf 16980599027) (lf 765693303735009300) (lf 16980599027) (lf 16980599027)) (lf 981891932693938220)))) (node (node (node (node (lf 1204359) (lf 107214866432054) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 8264916049926136627228) (lf 59926672416811) (lf 59926672416811)) (node (lf 15034138836) (lf 8265123247394833252438) (lf 15034138836) (lf 15034138836)) (node (lf 16980599021) (lf 9002812830075578630164) (lf 16980599021) (lf 16980599021))) (node (node (lf 11476885643) (lf 1135026965952036954) (lf 11476885643) (lf 11476885643)) (node (lf 11437512784544503480342) (lf 8264925065921484406828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101313244) (lf 990885382885965866) (lf 15101313244) (lf 15101313244)) (node (lf 3440941) (lf 9002893904764476096550) (lf 3440941) (lf 3440941))) (node (node (lf 1946361877) (lf 963849490866290704) (lf 1946361877) (lf 1946361877)) (node (lf 7047028805) (lf 927837185985019950) (lf 7047028805) (lf 7047028805)) (node (lf 16175145191) (lf 8707601867903835865096) (lf 16175145191) (lf 16175145191)) (node (lf 3514795) (lf 9003074055346641010738) (lf 3514795) (lf 3514795))) (node (node (lf 778267) (lf 837765192095219736) (lf 778267) (lf 778267)) (node (lf 7584096329) (lf 8855401027962940342330) (lf 7584096329) (lf 7584096329)) (node (lf 7852679251) (lf 8707628891700623392780) (lf 7852679251) (lf 7852679251)) (lf 13086670872))) (node (node (node (lf 2483200005) (lf 954870335869190202) (lf 2483200005) (lf 2483200005)) (node (lf 11611185293) (lf 927827290380222492) (lf 11611185293) (lf 11611185293)) (node (lf 9224371956933029675210) (lf 1135030259722158176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 9003001981259928535060) (lf 2023663) (lf 2023663))) (node (node (lf 702640716170477700) (lf 783705503086870544) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2072763) (lf 837764096744439852) (lf 2072763) (lf 2072763)) (node (lf 1990891) (lf 909835982755938374) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 7305793452179133595690) (lf 3424567) (lf 3424567))) (node (node (lf 14429642899) (lf 1008885487811231760) (lf 14429642899) (lf 14429642899)) (node (lf 614469) (lf 8855401021365870575662) (lf 614469) (lf 614469)) (node (lf 15772246187) (lf 1062924286098276360) (lf 15772246187) (lf 15772246187)) (node (lf 3449251) (lf 8707773038774536716358) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 138546787041304) (lf 319523) (lf 319523)) (node (lf 133605361361107) (lf 981901273039798344) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389599349) (lf 8707745985290935238668) (lf 8389599349) (lf 8389599349)) (lf 13087211544))) (node (node (node (lf 4764803079) (lf 131952334995528) (lf 4764803079) (lf 4764803079)) (node (lf 130853629149350) (lf 1008892084880998428) (lf 130853629149350) (lf 130853629149350)) (node (lf 8389402717) (lf 1004384090159480844) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 801730896981262372) (lf 3350935) (lf 3350935))) (node (node (lf 11745222791) (lf 702640711539064848) (lf 11745222791) (lf 11745222791)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1062970465587028060) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 1098976173398310960) (lf 3162439) (lf 3162439))) (node (node (lf 10537361547) (lf 963849493148254224) (lf 10537361547) (lf 10537361547)) (node (lf 7315628101) (lf 117653516124214) (lf 7315628101) (lf 7315628101)) (node (lf 1080994218402152620) (lf 8707908112678497615880) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539327) (lf 9003074085033454960744) (lf 3539327) (lf 3539327))) (node (node (lf 15503581351) (lf 954876376337989656) (lf 15503581351) (lf 15503581351)) (node (lf 51132995510293) (lf 1135030259721961544) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 738671705970737172) (lf 16577781975) (lf 16577781975)) (lf 1080953531236483100))) (node (node (node (lf 9740205143287027277828) (lf 981901280086278228) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 133603213598867) (lf 963856090218020892) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103322218653) (lf 990873288258060308) (lf 139103322218653) (lf 139103322218653)) (node (lf 3359007) (lf 8560172045895129923620) (lf 3359007) (lf 3359007))) (node (node (lf 9731932296) (lf 774698308798349328) (lf 9731932296) (lf 9731932296)) (node (lf 98530627489893313900199942) (lf 927837185984872494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927463) (lf 666607514862911496) (lf 16040927463) (lf 16040927463)) (node (lf 3277139) (lf 1062970465587003440) (lf 3277139) (lf 3277139))) (node (node (lf 10478164980977407000588) (lf 981870486713761816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 647241) (lf 119854821228598) (lf 647241) (lf 647241)) (node (lf 16040714415) (lf 6272631652368769122316) (lf 16040714415) (lf 16040714415)) (lf 981891930814890000)) (node (node (lf 90067113590792198824411146) (lf 1080983764853276696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16443416725) (lf 981897976518230094) (lf 16443416725) (lf 16443416725)) (node (lf 16846315707) (lf 8707628896098669903892) (lf 16846315707) (lf 16846315707)) (lf 94568939716652))))) (node (node (node (node (node (lf 286725) (lf 837765199141748782) (lf 286725) (lf 286725)) (node (lf 129204361732267) (lf 1135030259721961496) (lf 129204361732267) (lf 129204361732267)) (node (lf 12618104422856248672278) (lf 1080977168320561230) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 909808493555744788) (lf 2072701) (lf 2072701))) (node (node (lf 1812045835) (lf 116561319755860) (lf 1812045835) (lf 1812045835)) (node (lf 3422855189) (lf 8855446047466539712540) (lf 3422855189) (lf 3422855189)) (node (lf 1826911) (lf 882795693293994020) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 9002902910864219226148) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 7600842263873569800208) (lf 10134659219) (lf 10134659219)) (node (lf 1035945575865442498) (lf 1080959575597170734) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 8117233999950018412552) (lf 16577781959) (lf 16577781959)) (node (lf 3359063) (lf 7305793456577180106802) (lf 3359063) (lf 3359063))) (node (node (lf 121506572230797) (lf 783720896249823256) (lf 121506572230797) (lf 121506572230797)) (node (lf 7583948873) (lf 1135039055815114806) (lf 7583948873) (lf 7583948873)) (node (lf 62129722695729) (lf 7453223273088327909388) (lf 62129722695729) (lf 62129722695729)) (lf 89619862323216))) (node (node (node (lf 1597579) (lf 116561319460918) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 6862972507520915324956) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794139) (lf 1008923972329013334) (lf 1794139) (lf 1794139)) (node (lf 16980484317) (lf 8707745989688981749780) (lf 16980484317) (lf 16980484317))) (node (node (lf 24740957921293) (lf 123158389522528) (lf 24740957921293) (lf 24740957921293)) (node (lf 11585104751532957909018) (lf 954857684640120876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 129749620351024) (lf 942187) (lf 942187)) (node (lf 3178801) (lf 882798990016774186) (lf 3178801) (lf 3178801))) (node (node (lf 117108525670533) (lf 1134986279256506384) (lf 117108525670533) (lf 117108525670533)) (node (lf 6107553867) (lf 1135002771931070510) (lf 6107553867) (lf 6107553867)) (node (lf 7315742795) (lf 7231889363602151653384) (lf 7315742795) (lf 7315742795)) (node (lf 3178857) (lf 8117477227315245695044) (lf 3178857) (lf 3178857))) (node (node (lf 1269903) (lf 981880382318559256) (lf 1269903) (lf 1269903)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 909804095509233676) (lf 16443662515) (lf 16443662515)) (lf 113262784528408))) (node (node (node (lf 11074084997) (lf 1080971125435793466) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 1134992876326273052) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 747672311309844488) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 8707610890496253411364) (lf 8658067553) (lf 8658067553))) (node (node (lf 1171471) (lf 954842291477086224) (lf 1171471) (lf 1171471)) (node (lf 2072733) (lf 981879282807144492) (lf 2072733) (lf 2072733)) (node (lf 8929278100447367282850) (lf 1098987168514957382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 8560181056392919564330) (lf 3440955) (lf 3440955))) (node (node (lf 10330320810210796666888) (lf 8855364976076177129488) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7315480645) (lf 8855446057362144362542) (lf 7315480645) (lf 7315480645)) (node (lf 7584194605) (lf 9002812823478508863496) (lf 7584194605) (lf 7584194605)) (node (lf 3375485) (lf 9003056051943247773766) (lf 3375485) (lf 3375485))) (node (node (lf 1400995) (lf 1080966172666970136) (lf 1400995) (lf 1400995)) (node (lf 8929206034056162730178) (lf 981902372551442504) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 8117477196528920117260) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 878297595318222876))) (node (node (node (lf 11208351879) (lf 138549404860488) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688749) (lf 7896134290838605381660) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725718556701) (lf 909804096918732812) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293453) (lf 990882084149395492) (lf 3293453) (lf 3293453))) (node (node (lf 26939175854093) (lf 8855139796094808195088) (lf 26939175854093) (lf 26939175854093)) (node (lf 6778691653) (lf 963864886311043116) (lf 6778691653) (lf 6778691653)) (node (lf 16443613413) (lf 5460866824533992112136) (lf 16443613413) (lf 16443613413)) (node (lf 3342663) (lf 1044942872669356080) (lf 3342663) (lf 3342663))) (node (node (lf 12550627467) (lf 8855446040869469945872) (lf 12550627467) (lf 12550627467)) (node (lf 5302214727) (lf 963883575726948406) (lf 5302214727) (lf 5302214727)) (node (lf 7584211023) (lf 6272559594774731063308) (lf 7584211023) (lf 7584211023)) (lf 774708755769425936)) (node (node (lf 1368201) (lf 113257751363608) (lf 1368201) (lf 1368201)) (node (lf 12544308438262509764628) (lf 8043735292514105196622) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693419988264583272) (lf 8117306064141126238228) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94568939175980)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534318641198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695816810658) (lf 6420241642551826022428) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14430134423) (lf 8855401042256591503444) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227619420) (lf 1062930883168043028) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5033517067) (lf 1008923977362178134) (lf 5033517067) (lf 5033517067)) (node (lf 169328146415636) (lf 9298239962830412316700) (lf 169328146415636) (lf 169328146415636)) (node (lf 778319) (lf 990882084351082532) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 8707908128071660404772) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 8855220860888101011472) (lf 12013723795) (lf 12013723795)) (node (lf 8486466157489704943750) (lf 7600896323561772761134) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 6272631650169745866760) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 9002902918560800620594) (lf 3440987) (lf 3440987))) (node (node (lf 14832345237) (lf 927836086473162776) (lf 14832345237) (lf 14832345237)) (node (lf 7583948817) (lf 1080966172667084858) (lf 7583948817) (lf 7583948817)) (node (lf 132507192107241) (lf 9002749775282748817420) (lf 132507192107241) (lf 132507192107241)) (lf 89620666875928))) (node (node (node (lf 1089541) (lf 131952334995510) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 7895990175650529263644) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510733439179) (lf 8855446081551400173658) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 9002902902068126203924) (lf 1056863) (lf 1056863))) (node (node (lf 80999653353768227677749252) (lf 131954482544752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16845856947) (lf 94566053494828) (lf 16845856947) (lf 16845856947)) (node (lf 1990885) (lf 891820484734795844) (lf 1990885) (lf 1990885)) (node (lf 3375413) (lf 1062942977795948586) (lf 3375413) (lf 3375413))) (node (node (lf 116558232961156) (lf 8264979093723850162192) (lf 116558232961156) (lf 116558232961156)) (node (lf 129207314800843) (lf 927837188803641390) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 8707628889501600137224) (lf 16846266603) (lf 16846266603)) (node (lf 3342701) (lf 8707809066472044118084) (lf 3342701) (lf 3342701))) (node (node (lf 2214830105) (lf 1135002771930857496) (lf 2214830105) (lf 2214830105)) (node (lf 102157552558725185994768402) (lf 954876376337989704) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 1098955282677366796) (lf 16846315699) (lf 16846315699)) (lf 117660831105048))) (node (node (node (lf 13221601413) (lf 113262784528456) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 8855274910680699322396) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241869909) (lf 891787499385962504) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 7305676355290286866468) (lf 3162371) (lf 3162371))) (node (node (lf 5301985295) (lf 1080943082922508304) (lf 5301985295) (lf 5301985295)) (node (lf 516143) (lf 1135001672419442732) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1062960569982378058) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 9002956957358282653738) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527668744) (lf 8043735258429244735504) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7315480589) (lf 9298239972726016966702) (lf 7315480589) (lf 7315480589)) (node (lf 139104396091627) (lf 9002893888271801679880) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473789) (lf 9003002010946742485066) (lf 3473789) (lf 3473789))) (node (node (lf 11611185285) (lf 116553870278680) (lf 11611185285) (lf 11611185285)) (node (lf 8929206034056095482002) (lf 1135024762163740744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980628) (lf 8707854071681992327180) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 107212853280796))) (node (node (node (lf 13356032135) (lf 1008919579315667022) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862660497452) (lf 927827293198991388) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 139103322218715) (lf 1062926485121654796) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490073) (lf 7231925407792333471780) (lf 3490073) (lf 3490073))) (node (node (lf 3288473613) (lf 774698304369164304) (lf 3288473613) (lf 3288473613)) (node (lf 116561454579844) (lf 1008900882584829996) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443547813) (lf 8117197971152999383048) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 1062958370958917680) (lf 3244369) (lf 3244369))) (node (node (lf 1286173) (lf 9298239956233342550032) (lf 1286173) (lf 1286173)) (node (lf 131405532717199) (lf 1135020364117164086) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 7305577262904345001996) (lf 16175194343) (lf 16175194343)) (lf 837759150552727568)) (node (node (lf 1908901) (lf 1080980466318344216) (lf 1908901) (lf 1908901)) (node (lf 14295916693) (lf 9298113889528636407886) (lf 14295916693) (lf 14295916693)) (node (lf 8389615707) (lf 6567788569145960087572) (lf 8389615707) (lf 8389615707)) (lf 94568939323436)))) (node (node (node (node (lf 1335429) (lf 107214061633582) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 7600833263271384809500) (lf 1417261) (lf 1417261)) (node (lf 135804116164807) (lf 9298167936022699835476) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245789) (lf 7748434233061047418900) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13624254603) (lf 1008926176385433690) (lf 13624254603) (lf 13624254603)) (node (lf 11437260579116744491030) (lf 783720897994670124) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827023) (lf 882796792805621798) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 1062940778772693030) (lf 3326247) (lf 3326247))) (node (node (lf 14161436819) (lf 79169669480464) (lf 14161436819) (lf 14161436819)) (node (lf 7047028807) (lf 8855274920576303972398) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 7305649318299359805448) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375457) (lf 9003001997752602951730) (lf 3375457) (lf 3375457))) (node (node (lf 270359) (lf 94566053412888) (lf 270359) (lf 270359)) (node (lf 925793) (lf 927843785873408058) (lf 925793) (lf 925793)) (node (lf 16175186152) (lf 7231889365801174908940) (lf 16175186152) (lf 16175186152)) (lf 95668450738200))) (node (node (node (lf 4630585349) (lf 102265520717882) (lf 4630585349) (lf 4630585349)) (node (lf 11611234445) (lf 783712105122873372) (lf 11611234445) (lf 11611234445)) (node (lf 121510733373595) (lf 9298239996915272777818) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 9002920916466635718676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 95117487743109) (lf 138551552344184) (lf 95117487743109) (lf 95117487743109)) (node (lf 1126002723126591642) (lf 7896044227642150830124) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990887) (lf 1044942872669577284) (lf 1990887) (lf 1990887)) (node (lf 3522869) (lf 8117369126630537445418) (lf 3522869) (lf 3522869))) (node (node (lf 3691192343) (lf 927820693310603280) (lf 3691192343) (lf 3691192343)) (node (lf 1053955576127045770) (lf 8855392014166615818286) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 891787497708060680) (lf 16040943787) (lf 16040943787)) (node (lf 3375481) (lf 8707908145663846449220) (lf 3375481) (lf 3375481))) (node (node (lf 6509830169) (lf 123151745204248) (lf 6509830169) (lf 6509830169)) (node (lf 120410953392339) (lf 113257751363656) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306159701) (lf 7453367388276404027404) (lf 66528306159701) (lf 66528306159701)) (lf 131952334995480))) (node (node (node (lf 7231862348606289805445) (lf 119859854393416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 954848888547246108) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605853) (lf 1062924286098661384) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 8560054952304818077732) (lf 3285391) (lf 3285391))) (node (node (lf 13892722831) (lf 6420169578360718196752) (lf 13892722831) (lf 13892722831)) (node (lf 614467) (lf 927836089292013612) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1062964968028889170) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 882803388063301680) (lf 3260741) (lf 3260741))) (node (node (lf 6107144219) (lf 8043744265628499492880) (lf 6107144219) (lf 6107144219)) (node (lf 893021) (lf 102262634922038) (lf 893021) (lf 893021)) (node (lf 139104396091565) (lf 9002902895471056437256) (lf 139104396091565) (lf 139104396091565)) (node (lf 3383707) (lf 9003074072938827055186) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 131948912115736) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 1135026961187029064) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 9003074034455920082956) (lf 8121147447) (lf 8121147447)) (lf 981891931620196380))) (node (node (node (lf 9739988966106397196292) (lf 113262784872526) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 9298113862040845713436) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 882786897200971796) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440925) (lf 9002812838871671652388) (lf 3440925) (lf 3440925))) (node (node (lf 79724123619464) (lf 7822194185559232315408) (lf 79724123619464) (lf 79724123619464)) (node (lf 47834058006599) (lf 1135001672419835948) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 6051198663690790535176) (lf 7047274567) (lf 7047274567)) (node (lf 3162451) (lf 1098989367538040880) (lf 3162451) (lf 3162451))) (node (node (lf 85837127537679366701088780) (lf 85766739034136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1071978770998050958) (lf 117655797940278) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 8559955859918876213260) (lf 16040943791) (lf 16040943791)) (lf 927848735286345744)) (node (node (lf 1400875) (lf 117655797940248) (lf 1400875) (lf 1400875)) (node (lf 14832803989) (lf 9298122896727891165262) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 6567806583544469602324) (lf 16980599019) (lf 16980599019)) (lf 1008900885470511148)))) (node (node (node (node (lf 1335431) (lf 10939334710) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 8855211860285916020764) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034138836) (lf 8855419057754612645974) (lf 15034138836) (lf 15034138836)) (node (lf 16980599005) (lf 7305793440084505690132) (lf 16980599005) (lf 16980599005))) (node (node (lf 13624369291) (lf 1080987063388209187) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 783720901215895596) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 1062942977796333610) (lf 876645) (lf 876645)) (node (lf 3457325) (lf 9003001991155533185062) (lf 3457325) (lf 3457325))) (node (node (lf 46731190542357) (lf 981863889644208144) (lf 46731190542357) (lf 46731190542357)) (node (lf 4899512329) (lf 954858784151896110) (lf 4899512329) (lf 4899512329)) (node (lf 16175145189) (lf 9002749773083725561864) (lf 16175145189) (lf 16175145189)) (node (lf 3539297) (lf 8560181070686570725444) (lf 3539297) (lf 3539297))) (node (node (lf 188431) (lf 95662343831576) (lf 188431) (lf 188431)) (node (lf 6510157841) (lf 8265123232001670463546) (lf 6510157841) (lf 6510157841)) (node (lf 7718199347) (lf 9002776796880513089548) (lf 7718199347) (lf 7718199347)) (lf 107214866432024))) (node (node (node (lf 4630683653) (lf 963877535123947578) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 954848888547098652) (lf 15906218149) (lf 15906218149)) (node (lf 8191345281055680184474) (lf 1135039055815180400) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 8707908119275567382548) (lf 1958111) (lf 1958111))) (node (node (lf 774698310208405636) (lf 79168461275152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16980074669) (lf 9297996777246626889772) (lf 16980074669) (lf 16980074669)) (node (lf 1925315) (lf 945864779774967878) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 7453367404769078444074) (lf 3506487) (lf 3506487))) (node (node (lf 14429642887) (lf 1080943082922901520) (lf 14429642887) (lf 14429642887)) (node (lf 761931) (lf 963865985822670894) (lf 761931) (lf 761931)) (node (lf 1941613) (lf 1098953083654111240) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 8560235114981610897478) (lf 3506553) (lf 3506553))) (node (node (lf 352291) (lf 102259413696536) (lf 352291) (lf 352291)) (node (lf 120410819158163) (lf 1008922871206674504) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121131093) (lf 9002893890470824935436) (lf 8121131093) (lf 8121131093)) (lf 138549404860440))) (node (node (node (lf 4765048839) (lf 131954482479176) (lf 4765048839) (lf 4765048839)) (node (lf 130853629149326) (lf 1080949679992668188) (lf 130853629149326) (lf 130853629149326)) (node (lf 6510321693) (lf 738667311078342668) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 882795691481890852) (lf 3178761) (lf 3178761))) (node (node (lf 13892706439) (lf 7600761199080276983824) (lf 13892706439) (lf 13892706439)) (node (lf 1663171) (lf 8855392013067104190508) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1098999263142862940) (lf 15906709733) (lf 15906709733)) (node (lf 3211591) (lf 891820483057057840) (lf 3211591) (lf 3211591))) (node (node (lf 12550643867) (lf 9298122862643030704144) (lf 12550643867) (lf 12550643867)) (node (lf 6241689613) (lf 123151745351734) (lf 6241689613) (lf 6241689613)) (node (lf 1135039063399415980) (lf 9003056017858387312648) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 89619861536784)) (node (node (lf 1035923583015338118) (lf 963883575726948376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327672045589) (lf 131949449314376) (lf 64327672045589) (lf 64327672045589)) (node (lf 135805928259798) (lf 7231862348601457147924) (lf 135805928259798) (lf 135805928259798)) (lf 1080971123422527516))) (node (node (node (lf 9731907719) (lf 1008922875703066708) (lf 9731907719) (lf 9731907719)) (node (lf 102266595197074) (lf 9298122869240100470812) (lf 102266595197074) (lf 102266595197074)) (node (lf 1135030266232520916) (lf 1044916484390510612) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3408159) (lf 8707745998485074772004) (lf 3408159) (lf 3408159))) (node (node (lf 1204243) (lf 9297933711458680799248) (lf 1204243) (lf 1204243)) (node (lf 98531217785703672605851654) (lf 954858784151748654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 6567707497755597504520) (lf 16577798375) (lf 16577798375)) (node (lf 3293523) (lf 1098999263142838320) (lf 3293523) (lf 3293523))) (node (node (lf 10478164982626875768844) (lf 1008892084880637976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 794703) (lf 1080987063388209206) (lf 794703) (lf 794703)) (node (lf 8855513644349823500462) (lf 738667307924226060) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1008895936393117712)) (node (node (lf 90068884478223274941366282) (lf 119854821228568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134705007206597) (lf 9298140911126400680014) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250203) (lf 9002776801278559600660) (lf 16846250203) (lf 16846250203)) (lf 107213927415852))))) (node (node (node (node (node (lf 90119) (lf 878304193596047406) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 131949449314328) (lf 102815948431499) (lf 102815948431499)) (node (lf 12618104422856248573974) (lf 9298239990318203011150) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732019293) (lf 945837291111579668) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2885787659) (lf 1135023667417153620) (lf 2885787659) (lf 2885787659)) (node (lf 7852154917) (lf 1008892086491807772) (lf 7852154917) (lf 7852154917)) (node (lf 794719) (lf 891802892548751396) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 9002920925262728740900) (lf 3227941) (lf 3227941))) (node (node (lf 10403094675) (lf 7822203192758487072784) (lf 10403094675) (lf 10403094675)) (node (lf 963883583311200390) (lf 95665565122606) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 8559955857719852957704) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 8560172053591711318066) (lf 3424599) (lf 3424599))) (node (node (lf 14832345243) (lf 94561624227864) (lf 14832345243) (lf 14832345243)) (node (lf 5302198289) (lf 138546787582006) (lf 5302198289) (lf 5302198289)) (node (lf 7584194609) (lf 7748371178268217606156) (lf 7584194609) (lf 7584194609)) (lf 107212048367632))) (node (node (node (lf 1335443) (lf 117660831105078) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 783712101901647900) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133398278219) (lf 9298167937122211463254) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548161054703836) (lf 9002893894868871446548) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946296333) (lf 1135030262339436640) (lf 1946296333) (lf 1946296333)) (node (lf 11585104751532957843482) (lf 963864884029079596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 129749620613168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 891806189405732906) (lf 3244337) (lf 3244337))) (node (node (lf 85771907383428) (lf 837748700360425488) (lf 85771907383428) (lf 85771907383428)) (node (lf 58829979639883) (lf 7822347324439237607470) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 7305676339897124077576) (lf 7315742763) (lf 7315742763)) (node (lf 3211625) (lf 8707773037675025088580) (lf 3211625) (lf 3211625))) (node (node (lf 1826971) (lf 1008901980485435416) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 1080966173204283450) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 990868890009862156) (lf 16577880275) (lf 16577880275)) (lf 116559171977240))) (node (node (node (lf 13221568645) (lf 107214866939962) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349415) (lf 837755297430192156) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510321755) (lf 765686709819359240) (lf 6510321755) (lf 6510321755)) (node (lf 8658034801) (lf 765702099828031524) (lf 8658034801) (lf 8658034801))) (node (node (lf 1140973579) (lf 963849490866044944) (lf 1140973579) (lf 1140973579)) (node (lf 138550948757660) (lf 1008900880974020652) (lf 138550948757660) (lf 138550948757660)) (node (lf 1876069) (lf 945866978798223434) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 8707755008982864412714) (lf 3473723) (lf 3473723))) (node (node (lf 1261025489527685140) (lf 927820696129224720) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 5033730061) (lf 1008901982096457774) (lf 5033730061) (lf 5033730061)) (node (lf 8389501029) (lf 7305793433487435923464) (lf 8389501029) (lf 8389501029)) (node (lf 3391869) (lf 9003074066341757288518) (lf 3391869) (lf 3391869))) (node (node (lf 1466531) (lf 102262634922008) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 1008923970718318664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138554908754148) (lf 8707773006888699510796) (lf 138554908754148) (lf 138554908754148)) (lf 107212853133340))) (node (node (node (lf 13355835527) (lf 138546787188803) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 8043708243428550230044) (lf 62125695688721) (lf 62125695688721)) (node (lf 8389369885) (lf 945832893937762316) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 1044925280483147812) (lf 3375385) (lf 3375385))) (node (node (lf 26939175854089) (lf 702640714760290320) (lf 26939175854089) (lf 26939175854089)) (node (lf 5704818693) (lf 981879284820557868) (lf 5704818693) (lf 5704818693)) (node (lf 15906676933) (lf 6051162634893771505672) (lf 15906676933) (lf 15906676933)) (node (lf 3244363) (lf 1062957271447273520) (lf 3244363) (lf 3244363))) (node (node (lf 14698111115) (lf 1008885489422041104) (lf 14698111115) (lf 14698111115)) (node (lf 43435743043599) (lf 1008919572671742006) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 666609713886167052) (lf 7584210991) (lf 7584210991)) (lf 878296495001272336)) (node (node (lf 1908903) (lf 1135020364117164056) (lf 1908903) (lf 1908903)) (node (lf 14832804051) (lf 8265096221399022469198) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756623464) (lf 8560027921910960783380) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 107213926875180)))) (node (node (node (node (lf 1106053) (lf 1008901984982138926) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 774704901438930972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16577650887) (lf 8265123246295321624660) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227553884) (lf 1098959680723877908) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9597722763) (lf 1080981571400237142) (lf 9597722763) (lf 9597722763)) (node (lf 169332575715364) (lf 1134992876326813724) (lf 169332575715364) (lf 169332575715364)) (node (lf 1843423) (lf 1044925280483532836) (lf 1843423) (lf 1843423)) (node (lf 3211559) (lf 9003056033251550101540) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 783705508053106704) (lf 14161207443) (lf 14161207443)) (node (lf 4899528773) (lf 7822257252446690033710) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 738665108900970504) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490139) (lf 9002920932959310135346) (lf 3490139) (lf 3490139))) (node (node (lf 14832345229) (lf 954857684640038936) (lf 14832345229) (lf 14832345229)) (node (lf 794697) (lf 102262635036730) (lf 794697) (lf 794697)) (node (lf 132507124990184) (lf 8707610877302113878028) (lf 132507124990184) (lf 132507124990184)) (lf 107212852920344))) (node (node (node (lf 872488965) (lf 131954482479158) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 8043564128240474112028) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 138003542139091) (lf 1008926171352268890) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 7748542319452104507412) (lf 1007735) (lf 1007735))) (node (node (lf 86321394720907) (lf 1135039058432458864) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550758555) (lf 1135001672419295276) (lf 12550758555) (lf 12550758555)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 1098971775351783466) (lf 3391797) (lf 3391797))) (node (node (lf 954848892909928580) (lf 8855274904083629555728) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 120410416439435) (lf 9298086850338686091310) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 9002776794681489833992) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 9002956971651933814852) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 4832280600) (lf 2214830097) (lf 2214830097)) (node (lf 102158438002440724053245970) (lf 981897974504865864) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 8117369110137863028748) (lf 16309182643) (lf 16309182643)) (lf 119859854393368))) (node (node (node (lf 11074183301) (lf 116559171977288) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 837755300651417628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725718605909) (lf 945830694914506760) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 7453250307880231714852) (lf 3187075) (lf 3187075))) (node (node (lf 9731956875) (lf 79172890460176) (lf 9731956875) (lf 9731956875)) (node (lf 1597507) (lf 7822347323339725979692) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1098989367538212938) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 9003001993354556440618) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 8855391997673941401616) (lf 1269787) (lf 1269787)) (node (lf 761925) (lf 1135002771931463726) (lf 761925) (lf 761925)) (node (lf 132507057873069) (lf 7748524298456525225992) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506557) (lf 9003074068540780544074) (lf 3506557) (lf 3506557))) (node (node (lf 15369347237) (lf 117653516124184) (lf 15369347237) (lf 15369347237)) (node (lf 1744981) (lf 1008926169741606984) (lf 1744981) (lf 1744981)) (node (lf 138554908639444) (lf 9003001976861882023948) (lf 138554908639444) (lf 138554908639444)) (lf 927831143905607708))) (node (node (node (lf 1122313) (lf 1080977171206242382) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795126800) (lf 9298086840443081441308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709890977949) (lf 1062926485121916940) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522841) (lf 7305712384087305895972) (lf 3522841) (lf 3522841))) (node (node (lf 3288473609) (lf 6862963493724590800912) (lf 3288473609) (lf 3288473609)) (node (lf 125357547602052) (lf 9298167914032467279916) (lf 125357547602052) (lf 125357547602052)) (node (lf 15369543845) (lf 8559919828922833928200) (lf 15369543845) (lf 15369543845)) (node (lf 3260753) (lf 1098987168514752560) (lf 3260753) (lf 3260753))) (node (node (lf 51129237069837) (lf 1134986279257047056) (lf 51129237069837) (lf 51129237069837)) (node (lf 131405532684431) (lf 1080980466318344246) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319)) (lf 878304191582781456)) (node (node (lf 15637717129) (lf 116556286296088) (lf 15637717129) (lf 15637717129)) (node (lf 121510330785941) (lf 8043744299713359953998) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 8707610881700160389140) (lf 8389615675) (lf 8389615675)) (lf 954857689941966892)))) (node (node (node (node (lf 1597573) (lf 1135002774548742190) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 7822194192156302082076) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798001593970114710) (lf 1080980466855444564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599029) (lf 8560090972305744085012) (lf 16980599029) (lf 16980599029))) (node (node (lf 11476787339) (lf 1080983768276009050) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503578662) (lf 7600842279266732589100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 990883183862710310) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 1098969576328527910) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 927820693310455824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4899528713) (lf 837765196256067630) (lf 4899528713) (lf 4899528713)) (node (lf 13282160193960349040712) (lf 8117306057544056471560) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408225) (lf 8707908135768241799218) (lf 3408225) (lf 3408225))) (node (node (lf 778273) (lf 1135001672419213336) (lf 778273) (lf 778273)) (node (lf 794641) (lf 9298086856935755857978) (lf 794641) (lf 794641)) (node (lf 16175169768) (lf 7305676342096147333132) (lf 16175169768) (lf 16175169768)) (lf 107214061027352))) (node (node (node (lf 1409392645) (lf 107214866546746) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 9297942725255005323292) (lf 15906218155) (lf 15906218155)) (node (lf 138003407855819) (lf 1080987063925211232) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 8707809040083765051412) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 702640708586242064) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532077) (lf 8264979109117012951084) (lf 1532077) (lf 1532077)) (node (lf 1892547) (lf 1062957271447494724) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 8707664936990316838954) (lf 3359031) (lf 3359031))) (node (node (lf 5838675991) (lf 954842291477479440) (lf 5838675991) (lf 5838675991)) (node (lf 1053962173196812426) (lf 954858786567913518) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 990866690986606600) (lf 16846250187) (lf 16846250187)) (node (lf 3408249) (lf 9003056050843736145988) (lf 3408249) (lf 3408249))) (node (node (lf 6509830161) (lf 131948911968280) (lf 6509830161) (lf 6509830161)) (node (lf 133605092925651) (lf 1135020364117164104) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131123) (lf 7748515293456293724172) (lf 8121131123) (lf 8121131123)) (lf 131954482479128))) (node (node (node (lf 1105927) (lf 123156241842248) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 963856087936204828) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057749) (lf 1098953083654496264) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 8707628904894762926116) (lf 3293443) (lf 3293443))) (node (node (lf 11745222795) (lf 702640710331105296) (lf 11745222795) (lf 11745222795)) (node (lf 680003) (lf 9298086849239174463532) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1098993765584724050) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 1044932977064558640) (lf 3293509) (lf 3293509))) (node (node (lf 6107389979) (lf 8265105194513416765456) (lf 6107389979) (lf 6107389979)) (node (lf 761869) (lf 113254932742198) (lf 761869) (lf 761869)) (node (lf 1135039063399416036) (lf 9002920909869565952008) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408255) (lf 8707908158857985982556) (lf 3408255) (lf 3408255))) (node (node (lf 10847144907794593103878) (lf 8053653528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135158293) (lf 1080987063388209224) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 6125057704176870785044) (lf 7986667575) (lf 7986667575)) (lf 1008895937198424092))) (node (node (node (lf 9740205138888510980100) (lf 1135020366734786638) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 8265105201110486532124) (lf 3959873587) (lf 3959873587)) (node (lf 139103322218709) (lf 909808494965243924) (lf 139103322218709) (lf 139103322218709)) (node (lf 3490077) (lf 7305793448880598712356) (lf 3490077) (lf 3490077))) (node (node (lf 9731948684) (lf 8264916043329066860560) (lf 9731948684) (lf 9731948684)) (node (lf 47834057990151) (lf 837765192095285294) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 6124985639985762959368) (lf 7047274535) (lf 7047274535)) (node (lf 3195219) (lf 1062964968028782640) (lf 3195219) (lf 3195219))) (node (node (lf 10478164982626875818004) (lf 927827290380009496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1071978770998018190) (lf 1135024762163740726) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 8707529812508821061644) (lf 16040911055) (lf 16040911055)) (lf 954852740864573456)) (node (node (lf 32438747504683) (lf 1135024762163740696) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443416773) (lf 8265123242996786741326) (lf 16443416773) (lf 16443416773)) (node (lf 16980599003) (lf 7231889370199221420052) (lf 16980599003) (lf 16980599003)) (lf 1008913530458210348)))) (node (node (node (node (lf 1597575) (lf 13086818358) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 774704905868115996) (lf 59926403964965) (lf 59926403964965)) (node (lf 1753300) (lf 981902374564741206) (lf 1753300) (lf 1753300)) (node (lf 139104664527069) (lf 7453367392674450538516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13624500363) (lf 1080987066810892384) (lf 13624500363) (lf 13624500363)) (node (lf 67623924883483) (lf 9297942734051098345516) (lf 67623924883483) (lf 67623924883483)) (node (lf 942181) (lf 107758515421232) (lf 942181) (lf 942181)) (node (lf 3440943) (lf 8707908129171172032550) (lf 3440943) (lf 3440943))) (node (node (lf 5704458261) (lf 1008885487811084304) (lf 5704458261) (lf 5704458261)) (node (lf 57729259970569) (lf 1008901980485648430) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033582820) (lf 7453232278088559411208) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162467) (lf 8707755023276515573828) (lf 3162467) (lf 3162467))) (node (node (lf 778263) (lf 927837185984806936) (lf 778263) (lf 778263)) (node (lf 7583899665) (lf 981886981401952314) (lf 7583899665) (lf 7583899665)) (node (lf 16577896691) (lf 801717702841729036) (lf 16577896691) (lf 16577896691)) (lf 10939334680))) (node (node (node (lf 4630814725) (lf 1008908582051905594) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1008892084880850972) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956933029675162) (lf 630578720997998600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 137455464202462) (lf 9003056024455457079316) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 774704907479523466) (lf 837748699420622864) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16980074653) (lf 927836086473392172) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 990900776048754758) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 8560172049193664806954) (lf 3522871) (lf 3522871))) (node (node (lf 117657878806662) (lf 79172890853392) (lf 117657878806662) (lf 117657878806662)) (node (lf 893003) (lf 9298122879135705120814) (lf 893003) (lf 893003)) (node (lf 8389501035) (lf 7231925392399170682888) (lf 8389501035) (lf 8389501035)) (node (lf 3539321) (lf 8707854103567829532742) (lf 3539321) (lf 3539321))) (node (node (lf 417827) (lf 927843783054671896) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 1080980466318344264) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 8707754992490189996044) (lf 8389566549) (lf 8389566549)) (lf 138551552344088))) (node (node (node (lf 9597689991) (lf 10939727944) (lf 9597689991) (lf 9597689991)) (node (lf 130853629116558) (lf 85769960620060) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725987057693) (lf 76972189679628) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211529) (lf 891802890870849572) (lf 3211529) (lf 3211529))) (node (node (lf 13892968591) (lf 7822122127965194256400) (lf 13892968591) (lf 13892968591)) (node (lf 1728707) (lf 954857687056285740) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1062977062656868447) (lf 16443580645) (lf 16443580645)) (node (lf 3227975) (lf 909834881834975280) (lf 3227975) (lf 3227975))) (node (node (lf 14698127515) (lf 8265123208911926280208) (lf 14698127515) (lf 14698127515)) (node (lf 7315431437) (lf 131948912115766) (lf 7315431437) (lf 7315431437)) (node (lf 1135037413930598572) (lf 9003074032256896827400) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 107212047581200)) (node (node (lf 1368229) (lf 981897974504865816) (lf 1368229) (lf 1368229)) (node (lf 64327135043605) (lf 1135039055815114824) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515496) (lf 7305649324896429572116) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212853674012))) (node (node (node (lf 9731907717) (lf 1008922877850550356) (lf 9731907717) (lf 9731907717)) (node (lf 133053390676130) (lf 8265123215508996046876) (lf 133053390676130) (lf 133053390676130)) (node (lf 1135030266232520860) (lf 1062930883168428052) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440927) (lf 9002893903664964468772) (lf 3440927) (lf 3440927))) (node (node (lf 3422724115) (lf 783705503623921680) (lf 3422724115) (lf 3422724115)) (node (lf 98531217821732469624815622) (lf 963865983540707374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 7231790284410349322248) (lf 15638257863) (lf 15638257863)) (node (lf 3342675) (lf 1062977062656868400) (lf 3342675) (lf 3342675))) (node (node (lf 86322065875085) (lf 1080949679992307736) (lf 86322065875085) (lf 86322065875085)) (node (lf 925775) (lf 123153356161078) (lf 925775) (lf 925775)) (node (lf 1974385) (lf 6567779557548658819084) (lf 1974385) (lf 1974385)) (lf 1008913528579162128)) (node (node (lf 90068884532266470469812234) (lf 1135026961187029016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510330671253) (lf 8855446074954330406990) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 801722100888240148) (lf 16846250171) (lf 16846250171)) (lf 1135001675037114412))))) (node (node (node (node (node (lf 155655) (lf 107214061240366) (lf 155655) (lf 155655)) (node (lf 102816082649227) (lf 1135039055815114776) (lf 102816082649227) (lf 102816082649227)) (node (lf 14430134471) (lf 1135020364117508174) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658419804) (lf 990873288056373268) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5033271307) (lf 981902379597906006) (lf 5033271307) (lf 5033271307)) (node (lf 7852154901) (lf 9298167905236374257692) (lf 7852154901) (lf 7852154901)) (node (lf 778331) (lf 909817291058266148) (lf 778331) (lf 778331)) (node (lf 3309861) (lf 8707809048879858073636) (lf 3309861) (lf 3309861))) (node (node (lf 12013707411) (lf 8043564121643404345360) (lf 12013707411) (lf 12013707411)) (node (lf 1035941177349128326) (lf 1135002771930923054) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 8707529810309797806088) (lf 15503777959) (lf 15503777959)) (node (lf 3490135) (lf 9002893911361545863218) (lf 3490135) (lf 3490135))) (node (node (lf 10537312397) (lf 837764092583575576) (lf 10537312397) (lf 10537312397)) (node (lf 7584096335) (lf 954865381221662778) (lf 7584096335) (lf 7584096335)) (node (lf 7584161841) (lf 8560027917512914272268) (lf 7584161841) (lf 7584161841)) (lf 1134996725959720976))) (node (node (node (lf 1597587) (lf 123156241842230) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 7600842270470639566876) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033349713947) (lf 1080981566367072342) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056891) (lf 8560181044298291658772) (lf 1056891) (lf 1056891))) (node (node (lf 3020038157) (lf 1135030264486920288) (lf 3020038157) (lf 3020038157)) (node (lf 12550824107) (lf 1008900880973873196) (lf 12550824107) (lf 12550824107)) (node (lf 1892581) (lf 882803389875388466) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 990885382684278826) (lf 3309873) (lf 3309873))) (node (node (lf 954848892909928580) (lf 7822257235954015617040) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 50033081278475) (lf 8043708253324154880046) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 7453250292487068925960) (lf 7181262891) (lf 7181262891)) (node (lf 3309929) (lf 9002920942854914785348) (lf 3309929) (lf 3309929))) (node (node (lf 1237135) (lf 1080959575597105176) (lf 1237135) (lf 1237135)) (node (lf 50033618214931) (lf 9298239979323086733370) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 1044912086343614476) (lf 16577880243) (lf 16577880243)) (lf 116561319460888))) (node (node (node (lf 10000375941) (lf 1135014320964337722) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349391) (lf 7600896313666168111132) (lf 26941189349391) (lf 26941189349391)) (node (lf 68725987057755) (lf 74773166424072) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 6567806592340562624548) (lf 8658034785) (lf 8658034785))) (node (node (lf 3154255887) (lf 981863889643962384) (lf 3154255887) (lf 3154255887)) (node (lf 516155) (lf 1080958476085690412) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 990902975072010314) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 8707773023381373927466) (lf 3506491) (lf 3506491))) (node (node (lf 1261021641035644936) (lf 9298086833846011674640) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7315628107) (lf 9298167915131978907694) (lf 7315628107) (lf 7315628107)) (node (lf 8389500973) (lf 8560172030501967134728) (lf 8389500973) (lf 8389500973)) (node (lf 3416479) (lf 9002956974950468698186) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1135009369000722456) (lf 1351717) (lf 1351717)) (node (lf 8929188018558074372242) (lf 1080981565829988424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 138554908754132) (lf 9002920912068589207564) (lf 138554908754132) (lf 138554908754132)) (lf 878304192388087836))) (node (node (node (lf 11208417415) (lf 138551552344136) (lf 11208417415) (lf 11208417415)) (node (lf 62125695672337) (lf 8265069172313467502620) (lf 62125695672337) (lf 62125695672337)) (node (lf 105181121531399715726983196) (lf 990868890211549196) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3408153) (lf 1062939679261065252) (lf 3408153) (lf 3408153))) (node (node (lf 26939175837705) (lf 9297861653864642740240) (lf 26939175837705) (lf 26939175837705)) (node (lf 97926681115941660810297348) (lf 9298140892434703007788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 630578717843881992) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 1098986069003108400) (lf 3178833) (lf 3178833))) (node (node (lf 14698373275) (lf 9298167898639304491024) (lf 14698373275) (lf 14698373275)) (node (lf 131405532717255) (lf 1080977167783411766) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 6567707499954620760076) (lf 7449731119) (lf 7449731119)) (lf 878297594512916496)) (node (node (lf 15637733513) (lf 963886874261880856) (lf 15637733513) (lf 15637733513)) (node (lf 14295916741) (lf 8855392031758801862734) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756607080) (lf 8707601874500905631764) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 837764099630121004)))) (node (node (node (node (lf 1138821) (lf 1008913530592428078) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 6862963500321660567580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430036119) (lf 8855419056655101018196) (lf 14430036119) (lf 14430036119)) (node (lf 14020088513050675347548) (lf 7231925398996240449556) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403029131) (lf 1135024766928781398) (lf 10403029131) (lf 10403029131)) (node (lf 169332575715348) (lf 783720896786710572) (lf 169332575715348) (lf 169332575715348)) (node (lf 1827035) (lf 1062939679261450276) (lf 1827035) (lf 1827035)) (node (lf 3227943) (lf 9003074047650059616292) (lf 3227943) (lf 3227943))) (node (node (lf 12013756563) (lf 9297942718657935556624) (lf 12013756563) (lf 12013756563)) (node (lf 57729259987013) (lf 7896044228741662457902) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 6567779555349635563528) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277149) (lf 9002956961756329164850) (lf 3277149) (lf 3277149))) (node (node (lf 990878240020267148) (lf 1008900880973791256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 925769) (lf 1135009369000837178) (lf 925769) (lf 925769)) (node (lf 132507124990184) (lf 9002758782482003574796) (lf 132507124990184) (lf 132507124990184)) (lf 94568939094040))) (node (node (node (lf 1409359877) (lf 13087211574) (lf 1409359877) (lf 1409359877)) (node (lf 11611234469) (lf 8264925057125391384604) (lf 11611234469) (lf 11611234469)) (node (lf 121510733439131) (lf 9298167939321234718810) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 8117477200926966628372) (lf 1007711) (lf 1007711))) (node (node (lf 95117487743115) (lf 1135039060579942512) (lf 95117487743115) (lf 95117487743115)) (node (lf 16845856939) (lf 837764093523214380) (lf 16845856939) (lf 16845856939)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 7453286339975785627690) (lf 3424565) (lf 3424565))) (node (node (lf 116558702747780) (lf 837748703581650960) (lf 116558702747780) (lf 116558702747780)) (node (lf 1053962173398212802) (lf 8043735274921919152174) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726059) (lf 801715503818473480) (lf 15906726059) (lf 15906726059)) (node (lf 3482023) (lf 8707854102468317904964) (lf 3482023) (lf 3482023))) (node (node (lf 6509830173) (lf 113254932594712) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020455122562727954) (lf 1008919572671742024) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 8707664920497642422284) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123156241842200))) (node (node (node (lf 13221666949) (lf 116561319460936) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 9297996768450533867548) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389369947) (lf 990866691188293640) (lf 8389369947) (lf 8389369947)) (node (lf 3195139) (lf 7748398213060121411620) (lf 3195139) (lf 3195139))) (node (node (lf 9731956871) (lf 1134986279256260624) (lf 9731956871) (lf 9731956871)) (node (lf 565315) (lf 8265069181109560524844) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 990907373118521426) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 8707908131370195288106) (lf 3178821) (lf 3178821))) (node (node (lf 1946378259) (lf 954842293893496848) (lf 1946378259) (lf 1946378259)) (node (lf 892997) (lf 927843783054671926) (lf 892997) (lf 892997)) (node (lf 139104396091621) (lf 8560181037701221892104) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539325) (lf 8707854110164899299410) (lf 3539325) (lf 3539325))) (node (node (lf 15369281669) (lf 119852807815192) (lf 15369281669) (lf 15369281669)) (node (lf 64327672045651) (lf 1080983764853276744) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 8707908114877520871436) (lf 2023543) (lf 2023543)) (lf 927848736091652124))) (node (node (node (lf 13745036271623) (lf 1080977173353726030) (lf 13745036271623) (lf 13745036271623)) (node (lf 1369155862660497424) (lf 8855392004271011168284) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 139103053766869) (lf 1098955282677751820) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375389) (lf 8560090981101837107236) (lf 3375389) (lf 3375389))) (node (node (lf 79724190736521) (lf 774698305577123856) (lf 79724190736521) (lf 79724190736521)) (node (lf 1026937276495052932) (lf 1080958476622889004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041038983332) (lf 8707493781512778776584) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293521) (lf 990902974870536240) (lf 3293521) (lf 3293521))) (node (node (lf 51129237020685) (lf 774704900767711256) (lf 51129237020685) (lf 51129237020685)) (node (lf 1071978770998051014) (lf 1008923970718318646) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 7748299120674179547148) (lf 16175194287) (lf 16175194287)) (lf 89619861930000)) (node (node (lf 1908873) (lf 1135023662652096536) (lf 1908873) (lf 1908873)) (node (lf 14832804037) (lf 8265105228598277226574) (lf 14832804037) (lf 14832804037)) (node (lf 8255135803) (lf 9002758786880050085908) (lf 8255135803) (lf 8255135803)) (lf 954870334929666092)))) (node (node (node (node (lf 1138823) (lf 1135014320159031342) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 7895981168451274506268) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101255893) (lf 9298239993616737894484) (lf 15101255893) (lf 15101255893)) (node (lf 139105067180253) (lf 8707664924895688933396) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13624270987) (lf 1080983770423492698) (lf 13624270987) (lf 13624270987)) (node (lf 11437512784544503578646) (lf 7822203208151649861676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12987084341976450695200) (lf 882798991828877354) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326251) (lf 9002812839971183280166) (lf 3326251) (lf 3326251))) (node (node (lf 1220629) (lf 954842291477331984) (lf 1220629) (lf 1220629)) (node (lf 57729259986953) (lf 9297996778346138517550) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 8560027915313891016712) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440993) (lf 9003056040948131495986) (lf 3440993) (lf 3440993))) (node (node (lf 221207) (lf 95661135872024) (lf 221207) (lf 221207)) (node (lf 925713) (lf 8855392020763685584954) (lf 925713) (lf 925713)) (node (lf 1990771) (lf 8560054939110678544396) (lf 1990771) (lf 1990771)) (lf 10939187224))) (node (node (node (lf 2483134469) (lf 927848738104918074) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 85766739247132) (lf 130303739125901) (lf 130303739125901)) (node (lf 138003407790235) (lf 9298240000213807661152) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 8707854076080038838292) (lf 2056431) (lf 2056431))) (node (node (lf 6346382602072256233604) (lf 774698303697911824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1532061) (lf 8855274919476792344620) (lf 1532061) (lf 1532061)) (node (lf 1892515) (lf 1098986069003329604) (lf 1892515) (lf 1892515)) (node (lf 3408183) (lf 9002812842170206535722) (lf 3408183) (lf 3408183))) (node (node (lf 5838921751) (lf 981863889644355600) (lf 5838921751) (lf 5838921751)) (node (lf 8634058124478159274122) (lf 9298113871936450363438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 1044909887320358920) (lf 16846250155) (lf 16846250155)) (node (lf 3424633) (lf 9003074065242245660740) (lf 3424633) (lf 3424633))) (node (node (lf 303139) (lf 8053506072) (lf 303139) (lf 303139)) (node (lf 118211795902611) (lf 963886874261880904) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 8117450174931155845132) (lf 68727597867093) (lf 68727597867093)) (lf 10939727896))) (node (node (node (lf 2617319431) (lf 123158389325896) (lf 2617319431) (lf 2617319431)) (node (lf 96218677297294) (lf 981870486714122268) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332555767837) (lf 666609717040283660) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326211) (lf 9002776810074652622884) (lf 3326211) (lf 3326211))) (node (node (lf 13892706443) (lf 6862891436130552741904) (lf 13892706443) (lf 13892706443)) (node (lf 1614019) (lf 8043735273822407524396) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1044956066809110620) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 1062947375842476080) (lf 3342661) (lf 3342661))) (node (node (lf 10537361555) (lf 8855401004873196158992) (lf 10537361555) (lf 10537361555)) (node (lf 892941) (lf 116553870278710) (lf 892941) (lf 892941)) (node (lf 9298240007368016167084) (lf 8560235080896750436360) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3441023) (lf 9003074078436385194076) (lf 3441023) (lf 3441023))) (node (node (lf 11745419399) (lf 138546787188760) (lf 11745419399) (lf 11745419399)) (node (lf 64327672045637) (lf 123153356161096) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 6272631656766815633428) (lf 16577880279) (lf 16577880279)) (lf 1008913529384468508))) (node (node (node (lf 9740205143286557491204) (lf 1135020368882270286) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959840787) (lf 8855401011470265925660) (lf 3959840787) (lf 3959840787)) (node (lf 123709890928797) (lf 945837291984273428) (lf 123709890928797) (lf 123709890928797)) (node (lf 3522845) (lf 7453367401470543560740) (lf 3522845) (lf 3522845))) (node (node (lf 9731948680) (lf 8855211853688846254096) (lf 9731948680) (lf 9731948680)) (node (lf 98531217821735768226848834) (lf 95662343897134) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 6272559592575707807752) (lf 6912794663) (lf 6912794663)) (node (lf 3227987) (lf 1098993765584617520) (lf 3227987) (lf 3227987))) (node (node (lf 10478164982626875817996) (lf 954848888546885656) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8781650092016033906830) (lf 1008926169741606966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 9002677717688710758412) (lf 16040911023) (lf 16040911023)) (lf 954870333050617872)) (node (node (lf 58827026554891) (lf 1008926169741606936) (lf 58827026554891) (lf 58827026554891)) (node (lf 14295802005) (lf 8855419053356566134862) (lf 14295802005) (lf 14295802005)) (node (lf 16846315739) (lf 8560054943508725055508) (lf 16846315739) (lf 16846315739)) (lf 1080958479508570156)))) (node (node (node (node (lf 1204363) (lf 113262784528438) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 9297933718055750565916) (lf 59926403964941) (lf 59926403964941)) (node (lf 1835222) (lf 9298140915524447191126) (lf 1835222) (lf 1835222)) (node (lf 16980549869) (lf 8117450179329202356244) (lf 16980549869) (lf 16980549869))) (node (node (lf 7453250302387237781643) (lf 1080987068958376032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11584834533905444192282) (lf 94562832269356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 827459) (lf 120952655151152) (lf 827459) (lf 827459)) (node (lf 3457327) (lf 9003074048749571244070) (lf 3457327) (lf 3457327))) (node (node (lf 5704491029) (lf 1080943082922754064) (lf 5704491029) (lf 5704491029)) (node (lf 7047028745) (lf 1080959575597318190) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 9002758780282980319240) (lf 1925227) (lf 1925227)) (node (lf 3195235) (lf 9002902928456405270596) (lf 3195235) (lf 3195235))) (node (node (lf 86441664369572614215221262) (lf 954858784151683096) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7584096273) (lf 8855446063959214129210) (lf 7584096273) (lf 7584096273)) (node (lf 16846332147) (lf 882782497342357516) (lf 16846332147) (lf 16846332147)) (lf 13086818328))) (node (node (node (lf 9463472261) (lf 1008913531397734458) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 1080949679992520732) (lf 15906218125) (lf 15906218125)) (node (lf 9224371956933029609626) (lf 1004384089891045384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 9003074038853966594068) (lf 8658067577) (lf 8658067577))) (node (node (lf 774704907278172292) (lf 79169669234704) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417373) (lf 954857684640268332) (lf 1417373) (lf 1417373)) (node (lf 1990851) (lf 1044943972181205062) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 8707746001783609655338) (lf 3359035) (lf 3359035))) (node (node (lf 13745439023113) (lf 1134986279256653840) (lf 13745439023113) (lf 13745439023113)) (node (lf 614413) (lf 981880384332185646) (lf 614413) (lf 614413)) (node (lf 8389533805) (lf 7305712368694143107080) (lf 8389533805) (lf 8389533805)) (node (lf 3187075) (lf 9003002008747719229510) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 954865381221548056) (lf 1351843) (lf 1351843)) (node (lf 120410953375891) (lf 116556286296136) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 9002902897670079692812) (lf 139104664576213) (lf 139104664576213)) (lf 878296495806578716))) (node (node (node (lf 10134560903) (lf 13087211592) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 1134992876326420508) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8389369941) (lf 882782499154460684) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 909817289648767012) (lf 3293449) (lf 3293449))) (node (node (lf 7600842263877932630150) (lf 7895909104260166680592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1099005860212703327) (lf 15638241477) (lf 15638241477)) (node (lf 3260743) (lf 945863679390810160) (lf 3260743) (lf 3260743))) (node (node (lf 12550627475) (lf 8855419019271705673744) (lf 12550627475) (lf 12550627475)) (node (lf 7315628045) (lf 8053653558) (lf 7315628045) (lf 7315628045)) (node (lf 1135039063399366828) (lf 6051198665889813790732) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 734172510832263184)) (node (node (lf 11208532105) (lf 1008919572671741976) (lf 11208532105) (lf 11208532105)) (node (lf 12544308438262509879364) (lf 138546787582024) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515496) (lf 7453223277486374420500) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1135014318951071772))) (node (node (node (lf 79174032212100) (lf 1080980471888609364) (lf 79174032212100) (lf 79174032212100)) (node (lf 133052920774802) (lf 8855419025868775440412) (lf 133052920774802) (lf 133052920774802)) (node (lf 1135028616763703452) (lf 1098959680724000788) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490079) (lf 8560181053094384680996) (lf 3490079) (lf 3490079))) (node (node (lf 5570207763) (lf 6862972500923845558288) (lf 5570207763) (lf 5570207763)) (node (lf 127008023109831) (lf 981880382318624814) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 1099005860212703280) (lf 3391829) (lf 3391829))) (node (node (lf 10537361557) (lf 85769960259608) (lf 10537361557) (lf 10537361557)) (node (lf 647185) (lf 1135030259721961526) (lf 647185) (lf 647185)) (node (lf 62129856946281) (lf 7231862344203410636812) (lf 62129856946281) (lf 62129856946281)) (lf 1080953530431176720)) (node (node (lf 102816082665643) (lf 1080987063388209176) (lf 102816082665643) (lf 102816082665643)) (node (lf 9003002017000365523092) (lf 1008919574282502222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846119099) (lf 882786895388868628) (lf 16846119099) (lf 16846119099)) (lf 1135014320024813612))))))
set_option maxRecDepth 524288 in
private def p31998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa2344c6cb0d11198636586608cab1c4432a46ef8e221bba331c7110cc51bee38886fa8d3f1cbc34f469b8e5e1a6a357c7390d5d1c1639c87048e5b1d1c3a246ff8e8e1bfa360c7470d811ab63a386ac8e3b1d4c38e46578ea6195a384c7530e111c0e3a987028d7f1d4c35f46b58ea61ad2387c72d0e1d1bae39886ea8d4b1cc435246e98e821ba233fc73f0cfd192e39f864a8de71cfc37946338eb218ca390c7550c651c7e3ab86328e3b1d4431944a58e3e129233fc71d094919f639084a4833f19fc0cf46798cfa067a32bc679033d002e32b800a8cab1954005464f8c9e002a325c64b0015417602783fd1f050a7e163829e85470b1c15142a5858e0a92201c489080510162448404875f0b541d7505b890a125a178c2d705e10bbe16b82ee825f123c0974f5f85ae3d7a815c1c3205540a616e90289fcf137c7f34ffb837e3fea800c52720013f6616d8fd89fb70b6c7ed4fcd85b63f327e4c2c71f913f4616d8fd09f7f0b447df42ed85ae0bb27e5c48f1f9541660258f7ea0af137c7c24f7b88e63dea7c4c4e11f113e360278f8c86ef124c1bb420983860822106c1c30419082e0e1820a8873123c21c42eb85ae0baa174c2d705d10cde16d833686630b6c198432f85b60cba7bbc1c51eed0dc6249837086df124c1b7437589260dd21e1c2dd0785076e0e081da841f070c107427b838a09ea13fc1c504fd0f2e16e83ca878b0b741e2430985b20c2220ac491082909f60e2827c85030714140421183860842185c2d906150c1e16c830686070b64181430585b20c12199c2db06650cd616d833487930b741e44441891e110221ec48f087910ee247843a887f123c21f4f6d85b63db224cc48d0931405e0e190169f8707147e1505580963e1a829c4dd0b8941462b78592a09f051438b86698e7219a2826c56f04b510be21781a88cf719ec0cf504b80760b9a824c3f90b8d411e25985c4a08b1aec383c7190e0d1ae639c86b8a087018c0d450418ade163a81fc3f302510bc627282f0a07b152c2a784c2a077036406a802885cf0b3c17343c785ba0f1a81cc0d11f4140de06681a8a06b191c22b902f035e1c6e38d81750cef1b3433b42ef808a0bba819c56b0ad2130a818c7170e6f1ce439b502f890a06bc22b8496878f16b41e3502d9dce38341e98ef6878f044c1e3502b85b614e426146978d961a5a814c1090791409e28285010c79409616e8109078d408e16e83c6a0431c9c32fc7110cbd407e16c84fd060d407677683631de5406e6df83631b8d406678f83631e4d405e29c809d041d405631f85b90c15404e05a80f483a306fc27581d0a02306ec04281f8a01f0964806c5770ae6130a0fec1bb010a07f2804c97f119a028c4c95007a00e40246db83431b9540268039009068236e2805c31d09960b9a804c347200f37146e183591b6540161aa8351067e3c8a801c349068a3cba800c1bb011607f27ffc1bf04723fea36ac7110da93ff627585c49ff701240e84ff989c6187c2e24ff78c423fd61f885c69fe712c425986009fe312a425586009fdf047c0ba4373891a034c1b94fed8aca0b2c13280c704993fae06880f49fd31a543404fe789c2136c73d4fe58a8614fc5764fe381a603ca7f0cfe109ae134c79b4fe19cf6133c73e429785920a5a7efc65d0da13f7616c806501ba0c2a7edc09306613f660ae815906613f5e248813b0052055c0d44fd58e2a19c63a386709fa717cc2f884c28183034407b40bd817a003c0604fd181260cca7e7c53506660cbc01085f709853e4e24980dd1f253f3604983349f9717dc1dc843c9f9317bc0aa82a29f8f17f47e2c5690c790bb602782ec9f8716b4089827e9f8303440784fbf89ee016c17e4fbd83923eee03a86830cbb1d0432e4fb98ade16427dbc7030ea619927dac6230ab53ece10a81c89f6312b425383069f5f0ab40d44fad8b1618f27d5c1491f5317947d3c66b0e321cea7d2c3f902513e8e2b685909f4315bc12e4f9f859204cc2e982990bca3e7635a87530e6504be2fa843c825304bc00881289f373e6c111822119dd3e6e67282251a313e6604880b69f2b0b6c7ca4f978df204927cac539013a0cca37cc105020606a2345c6f90d153e4e2bc83729f23124c2bc83769f1f04ec0d4469389260dca32cc6590d251b8634886d98e221b82326c64d0db1000e001800109ea075237cc73f0e451a5639f86948ca7194c37c472589e60bea328c6510e491b6e32886da9f1b0b5c1fb82ea8def0b5c27682ec8dcb1b9439886f68d1b1d043464f8b89c213b42738f329f13137426f8e7c9f0f0b5c26f82ec9f0b0fdc7c1c2d705dd3e0639f868a9eff0b5c176455f837e074209dc139027600a22adc55f0952156a7bec48f01a6033c01483bb087a10ec29a83329ef717d40ae843c9ef3164426d85929eef041c13f4f7580f601f401445cd8402096a2e3c5cd0956171a6c8cd991b22089c7554d998446088410a8d989ee735ec733821f1c893dc67478e69044a362a7b7c227044636aa7b6c15902ba0cd20e4c1b703913dae0e084b303b53b5676a8ed70b0e3c5276ac5850b023b527b4cf631eca3d9e5ea839512753d961c6839106f225027b1c38f07260df45d74f6180c6019c0d44f5f80960bc27aec04702593d6e7ad8f5d005a00c46af4f5d9eb633cc01b8ce29eb700bc01a803919c9) (ReplayFast.packedGroup 6 0x42128b0c6c10e41454e1f484149fcb454c7f28ae8a2bf0e641c08a68a2bb0e1c52d515b835e054c224906fa0de416a8acc1330ba60a628abd157044e089473251579b4e088c6c351559d163bf41108dcea2a73f942a38c36a2a32b144c78ae9154e14447cf514f8a8218428a6c4471301452e0d98148a29317442f04f23826604d45524111a00e1c94791835d1e910436088810d0351451e2a1853f15e52a061d9841e888b116422d84451501451620583fea28701040935141951202a4577513f801a005c05f513da27a25941bd8944a27b0e541bf8bfea27744ec89e8bdb07162eca89ec385073a300a89dc969128a0e0c49e50b780e242da861c20d0ae2430a89cc57901ba0dd2879c13721e544de04891358a5e0832899c37b071a2eca898c20d012a024407a512f86f60e541c68932a25b44ac7b18c34a2570e4c1bd8c02a253168c2e45127826e17540cf86bb052d039601f80b681c7054416381ad01ca05c407180e7224b19e4334814281cb19cc33786690cae03940a14fc99f92058413d4a79872e29e2891c4e30b89443e11a855aa1eb15e487a50e180e205227e4cfc3221e09f2635c537041d29e653c82b718d6110c22c8499186931ae5d28c6b0c060afc2ad8aef0a8e2e0413a85ed140a04cc870860d0c1e18a42de8297182a1adc23b86c11e223f248688c30a1c31d0c35f8fc918624366236849898d70e5461a4a798c0631ac3208a7911ca14fc23290e1125e0e4c4b282b5017a156c47c80a91b96233408c81ab02f635d433a81290e9a11a486c860ca1c3119429f86410bda054430687430d7e0a8c13a892096a704640d5817494f331ac320860314f22d4c15a80bd0ab643841338a1d0a7e02940d68993023235d409484651b9605ec33a84690e9a2b94888c5eb0c1943868708a1d0a7e029c6d450e18a7e02946d44b5396a6180c29f80a521c20ad405e855b1b5143861cf90e096a70e7c5424a7998d644445a98465149a25fc520845f036204cc13a8a71082e29e452e85d500e20a5c890c149223f19ac35d4b538c822d4c526897f148214fc2f681b1026618343a48669029201c452e4b538c8206b429f80a5210a27145a9811902664476843817aa237046488cc275222f17b40a882a321be05d288ac2851a754446888911388b211945425111873e19045428ba1035a14fc052908498d7180c4b48a89035a02942329111174a444c61a82b5017a156c577854718da31ac6d48a0517020464099817b1aea19cc33781290cd2050c07286571b9611a40a98c30a2270e544b4511188ca02940d681510bda05dc33786bf054609d45c0510f8b5610f2886c04100fd442e7be807ea21309d47e4510788aa06cc7d95101826e4402882c6ad0ccd440e083827a9f67416c7d9860aa203122416385d504ea43fe14b90fd8d7a18ca87dc1d704b943e681d825ca1ef0b7416d843aa1eb037412e50f38baa0a5a878c07f21df006409250eda0c205c2875c161035143a621f90e783461a4a872c5ed0bd62e72871c67702ed438613382b515d5437e33a86c6a10b05442f6908502ed4376830817aa1b719a433c50d98bd6258286bc6770c15435602380b6a1a7068c21f50d184fa09ec0878fca83ff07fc805c0dd2015433e11b8fb8a19b027410650cb80823df401450c99f66416a863c1a301ed431602282eaa18714e434950c18aa616420b9d06102e542fe3388176a17b033407a50bb89ce157a0abc15702b23dd27ebc0b11fad42e60ab8159005142de0998148a16b36946cf83411b4542ce1a28ee4a163175c31e50af8b4e18f2856c04d0abd42ae3288682a153018403f50a7a14e0d6c1a48edca14f3b841a28eee854b05442f682a4a14b14bc10550a38ade03442c980f703ce3e82850c499031a3faa84fc7050809427602582eaa137095c12e8573041d1b5e34486d6885317bc1918428a13301f405980f8a12f17fc2205095847e03e2849c5510985424605980af0051423e11c908d83d203e2845c047017142262fc815f04f20aca365c53f0c8211940a985eb064618343658428a10f19cc3348144a10b183433bc6770e9d420e06980f6a1030844120507f89ca0ba283ec67102f541ee23c8498a0f3057421f50778a0e0c22365c6cb0e9941d608d8174a0e7034c07a507181a2096a837cfd502ed41b6068904ca0d73b841a88da4a0d300fc833c093017d41961a78d9ea0c7052c0ba90618ce2199a82fc18d01f1402e2bc825aa007105c1844fcf89be0ba27e2c6530da53ef682d860d1f671cb438a4f7d80ba017c0d446558caa19f23acc56d06e91d5e2b6858c8eab15b42c947539cb6135473447518c86117482d474787a237fa3a2ccf307aa346a3a0c56f04b11cfe35f82a28e73044c2d682808e6303347be472f80623ef224bc647092d1c961a590028e3300cc80545f38be63f12388c2d10e491c3616d8fce8d9b13347d9424d859609320fdc1bb03f50ca6169832885ef0b4417b42fd85a20bf214cc2c9053107560dc81d4852b0b2414a429385920a4a150c2c7054107e60dd81f8875b0b541d642f985a20be217dc2d105f50ea616a83a887630b541d843ab85aa0eaa214c48708511b2636686c88d7b1b3435e46b38d9a1aca336c6cd0cd9067e38c819e8e031c6438046758e3219d2365c7190e1919ae38c866a80171b2c00546a98d96)) (q (ReplayFast.packedGroup 6 0x135c34b8045009e00ac007810101fe33ec9048d7d009e011407f91e10012341c022804f07de0d7c681400981fe013c022849d23c21a5c326800f020233ec9048c3f000e00240028011074607ec3118d0306923404199833522e60a0425990af094215b428e8d0489430ccc1b0836719fe0c4c38841fb809e011434a8c3f19f6135c0db8599000a0044007800d05aa0e8c2aa8df704fe33dc25985a70b563eb468281fb0cfe149c680833507de45cc86841fb894213d40fd8cf50486076a904c2130436481c67b50ff8ba643fa8fac3ef1a051a5e34b849c9aab1b0415146978022013c02880450d2e34b66968285050e33ca696ccfb0512343a34bc4b904fd127602280510056346c24e8d5d044e134c6be8045009e342407f80511a3647841e6849d1aba0cfc6aa8011001e1a5437982831a861a5c19a8423075e165c90c4697897214e41408d2d0536482a24ec045067e35540288d1b009e342407f91e1079a0014008800f074614b419a8423093a1a5437983af23ea128c2cb8d432412486c69681fd05360a0224ed1e1001e011419f8d550a5a0cd421180511a36013c68480ff079a0014015801107461a041418d43243648240e48d2d093612741d786fd0d2e07f414d827aa4330a0414d82a72431486e109822704363574696852f240d48669058d2ca4270a9c80b52098a5e08d49009173041d481e153820ea403188c6fb51e1800a0ba27f4c5f5087137de29782350ab936fe29785589afb1a040e44c598bb2130a3a2c4cd0391198e2968332815714e419a4073898e478485581c8800b012c0228051009e00ac008800f001a131425584e909ca137c6be8c5907aa00146ae87451fd233c2002c00d001e00440158c5907aa37dc0028dd307aa13146c584a9094e12ac039859b04fe36c2039c07303921a0432686870cbe1a0c32891e31b7e0c2420086f301fe0ec42118335067a371a039c213043a366c10782a724110016006800f002200ac62c83d5000a0d5c7474005801a003c008802b18b20f546fb84a9098a01cc90081c90d0e197c331831f01d201e403a800501554806007821304363b4410782a705063c62055c11b00de02aa039c00d001e00440158c59098a089c0e486870cbe198c074811d023e01cc00280aa9bef12ac9004c59895613146fb9207095612a426284a718b20cfc1ab9212a42b057422052139c7e379c718859924260cd419986810d0e108c1b0864d0de6197c9088e29061210041d8831f01d2001c03a5213a42a35ae1428e1698b312a426284a71aea357c6bb9213079e1a0434386831ae2193432f865118b2478c6b54c5998b20c1c184840f067a35b419a92178866480e1b481a89afb12a4253802b0022003c00692031afa481c90b8d751abe35dc2cc92130d0219343799219067a35b290cc3350666108c1b083a9242210041848d6aa42712ac26282850392359c10e92131ac5485e25583571c7e379c142827f1c2d48560e4821b1bf2484e1538280a41b0af4140520799e63424255828504fe33ea6bec011240e12ac6be920d05120d5c907521189e60c5c02c82faa41f0a1c738520d895609fa905c525043e07f26bec27f050e0a246be5207895600449038d8b04fe48261418db0a40f12ac00883571d1e0a0c13f8f18a40b1a343274fe9844e0a0c6a1828105360a9c7f48d2ca40712ac262802b002237dc90192019d1a00449005203802212ac144828704fe39ba6fbce3b1c7a37946b98227050a3854140829b054e37dc7f4c52503923fa40fe5201850609fc78b468f83aa09b4352868ea3ff011c09691fd803e02fa8fdc42b205147e639985e4a3ef007c05d51f58202166c1d751f38a5a15728f8c017017546be01f91aea3df004400f80b8a3db188c2ae51eb86363f7a8f4c01f04f5479e25c827ca3cb089c0e451e3863e13cc02c851500ea0e2c17d51c1862e47028f0c4f30b0247828eec4f323b947861898514a3bf01d48108514a3bb0c4c8edc5870a2947662798514a3af164428e51d5830e02fa8e9c0e101713f7e01982e71fbe01d28e8c6d90cf9473e258855ca367082c8d98208a39b1ae433c51cb896215528e4c1352292471e7d38144a38b14b47e851c389c618742e151c180b201da8dfc4b90b8946ee8dd8332a37b09f413d84b30032076a8ddc36105f546e629c809d04210eb607f8599075946de24580cb033d44be8978f65175e0dfc49c51b58a0e01ac0ed51b38962005c0ed51b18a5a3f328d7c07f235b005c05c51ab880e0c2217bc4f305ed46a62158fcca34f101c8d2c0610611468e27482e8a3431aec8cfc66b02890bc61f782f0a33b14b42aa519b89be461282bc04f20ad466602884ed1f05465e2d1827ca32b139c11e8ffaa3270f34174519189ba17227aec1891eb9463e048820885fb0c5c279805905f940962039024a31b101c8c5c4fd06114626084812aa30f13a41fa82eea30b01147bf5183858e17b438e46d78dae07228c0c4b3060e0f028bfc1c3038209621e0c3c1082942be2d590aea2fb17b430645cd805240ec2e6517b814a06b40bb517989d241628bbc5bf0b824032101c25b04ba080c0ec84c2a2eb17442ee517382ce17fc21e4fb38c863eca8b8c0cd019e00a28b7c1510bda0a8a8b6c5d5026e0a628b5c2b7213545a622e8176a2cf04d42e88402a2cb1ae4361516388ca) (ReplayFast.packedGroup 6 0x19ac56390b723d623da962d2b109254af60c080b6a52f011c94b46d98db207bc36c81cf23d64af293ecfe724fa346295ed2bb0b0a4af2961c1ab02324722960c63b0af2407c00b80d9257f01a47d7d09b1f5e095a95ecfe70636346295dc8ef252a15e41c58abc9f7f003495846d9839e4ada348c6910db23efa95cc53f15954ade2c285871d154ad61f7909ca56701ac18352b1811e060405f4ced9d1633b468c52ab916e4a9e1328982a5472a3c13288eaa4e7003c9395295a54623ba942c0591fbd47ae25484a725551a3607691ea8a431a3429084a49d3b0ab404c909a99db0c5c74041cf839e3a7427584e10952129c57781e9255623dc07580ed1ab64a346764e9d8b0a3a7275dc63b04fe09f4154810b03513a660c581289a3f024412b472b85e6101236ac2b9050115262e985e08a4705140cb8170839f3a742c184eb09da12a4262863703ba07a40e78aef13224a54070928504e21aa4394872b0daa347c2dd85b915b62bc42a486250572148c292846f24863f346934d1f9a3e352c27a83190a291b562c182710d521cac39486a70daa12a426286371d3216ec2dc8adb059e2bc42a486250572148c292846f24863f3475d4e998b0612a42628e99063a0b3c28a8359079a047427a8e9b24ea37ba94ac58309d613b447b92a7252a03ac1a78ce8a52b2aa44c884ab251a4a5c94a8d091a86046413a92af94360adc55b52a78b0623dc95389909d830b0c05e4e999d3213d402b868f048609149148ec0a54f01c45634e9da54e3a72946c6370b724a345784e9d83d212a425392ab1d393e2e31d81871f2d3a7627081e91ab2077474e8057039e13ac7ac8f8b095613149578dcf01ce23e42dd91eaa55f3d6494b8e3b252a0a1c78a529584fa09fc15b9294a5134a842bc9288a50b4a14956c1a701e14a9e2c392a7094e07a425492ab81824a72954c0d30af53c7618b831d1e3940868108074a54f07a447b92a701d603b467752a789d6264457788f7039e07a494b80ed1aba341c2dc811915e20b0c50d52a588ea1892951c26515254a8647c929f84ca2a6a944c8f913262aac569929f0266122c16182b9143a4a2455c529f95e629e447c529da10615ea94dc4a924f6490c04882b7017d4a6656f85b915b94a5e0c38125252b007c05b529380ae3f7a948c133251f046488ec1ab22394a36312928b831a02f21e5c10d07953d2622783231e914a2608c80e2a50f047450a52858952129c93780f1092603442bd52838ba61792940c5d321f949fe030901ea4fb0c44740527b81a2095a93cc34f06ae35fa93bc091017549d60c491fea4e7005c03f52718b7a16ec579526f834603c2917c033063a015c90e922f00e949560308306a2af1ccc2f0473183461cc22e6d17f0b99080e8068202a24f122489350fb81b243ea2d3c63f0b4d45568ab9154a29f19048a75169835e45a2883c643220d42de0d890b6a3cb13e492a51b7806e479289bc2cb236d10a60aa8428892f121424b502580621d121e0c5d707811c661f59024859f0b3c38c4f7b846e44da3acc0d30eb1123e2478f7aa4db068c07a4ce581d603b4672526b86260c6473a47cd8f9a0e043e4526990aa0de443447a18f3a0de43d052678026005481952658096419a931c42b066949860c5812ca4bf0104095525d89f213ec31e525788e2495a92dc5d3052d4966048808d04b5495e1d98f3b82ba10f26abc6390c6e16bc8194d4d9aae0c7c1898d4c9aaf3cec18a8d56a303006409c9180a4ab14a426d84c29e3713fc1834d4f80ca06a24b1c38d07220e3c4b14d47819e06a26a2cf1b1a8a353c1898d469a8b351478dc31b1e3535166a78d44a4a70c3418c8f42a4a313d40ea524fa49e0a141418e2aa49f38441448f0aa49b493478b82891c29493614282831c793c6e18f83151e35353e18c830d1a9d1eae85782808927124c06981a88f531ea43d584c294e325fc08e8a70851f09d4147524b8b2607c42b581daa49346542ca52478ae2130a922c09b08660cd2921c091041d490631b8624a1d7123c875523f835e05d291ec7370bc148ee2d1827ea473168c2e252378e061cca91acbcf0c8e456a919c7290d121d1286ac18721a948c62769058a45f3e0432d522d897212ac2ae52078122481a915c047020e061c092522981220832913c6610dc5476e26691daa44b09fc15952238b76305a910c0570e5d487e01b84cd044207221b1c3632431487627a805703a90e9e297820e85eb0e9c17a864aa33f467c358521b8a5e155a90cc05b09ee0bea905d04f20b5473e25391cea413139482c51f589ca457e1f782e8a2bb0f9c177514d8b460a0237bc0510ded434602783f7025542d62468491083d429e50185b91401127624e90a713ee11744fe50a78892114c50150778bde45848845031812214bc2ad82b9041d0c161828303001a129c7bf4f6b897215726bec24503a93456296832e9a0701841824cfb8c86184267bd0a7216933d66b28e03068a37fa61fc4590bc225e6818905a8d2f01ac83b45a7890a11542db849720621782250d15f22ba294224ec979229a25ea004c04500a2478400483ef06aa34521a4cf6b04fd002624e8289001107ee02d81d4801312740228051009e34b4007804f008a1a5c9048009093a135c2cc91e1079a00ac0e486810de60ebc21183351a0210948fa4009893a))) (q (q (ReplayFast.packedGroup 6 0x2a04210532ba3d6250a994c3eb08294c760189025062e01647dd53098c8e3afe0a48fa70bc1250e0e78ebf0952250c2bc932904463664110820b041a0adc153800f003e36bc092931ca24304cc8904943839e3afc98481c70952129c2bd932b0446366411082511286137c6dc933103de3e6a998c31b01da24ea4a1cd8d0952129c2bd8243098a45540f892551b7a250c7c0872323b909ae13581c8a657073c75f9329a6124ca2135c6850d4a09aa984d33109ba4c249955331a65608841118dcf8b0e373a995c58526554cb61f98e98a6574cb40f7932d09be4cac6778db906364cbe07688eea65b16142c38dcf26570e3c07588eea63719147cf52e1863a23ba96fc01900fd427e09b82f3213d442e75d82b29d7f073c254910b26364cac111821525be4b849148d2b063e0c6c75f52e18af212a47b48499252e3fdc90352dfa5c215e496f532ba6364ca647b8ac713224b2603892c8a637161498d532584ea23b298dc4ab09524c9410a80bd056e061c9218df904fa4c6a993c1f104a2161c7675325817a063424c93210af2258c94a53239ab23ccc1888f40a6434c7c55e838b11dd07ee27b81faa63f0e741c188f0a63b0a0c6ba4deb9bd60a146f7531b85063ad275fcecf09be3afa79ec44f1e794c6631f814a9a5b071c6968d090506350a98bd2e7087d4c56337870908514c4e08f8178a1bb43740a3417ba60205e60bc819102f54c062dc86410ce619d439b874d202a18443169300a6231d34888530f807207220a5c5e70e7619ac0a3c14b0326051a986c11f20694c2e0cb8174a613088c6cc822126120a9c6e982851b5d4c2625584a904463664110820f1ba6007c14282811b5d4c1e13a8eb4a60b1d0c3045207a60a0a241418ed1240e3c62982ce3f1bf20a1492182a71c2d4c0e35c925aa603160c2ef52fb860e036412b52c18842107c1f2841482bf057c7ba52a98a221b6294dcb4904c225a26bcc8d3023222e268fce8b1a320c7473d44eb9af2347a0e7c4eb03de4b040e78e818952129c7f592a901e92c7e4f882f313c1250e02d9250839f13ac960807d03c607a403681cf0952129c0778f8b253615ec254922912864adc25392ff09323a044e98b5d17b62c7c97d8bd4a5ff3fdc27792fd87de0baa97dc5d30266191c8a586650cd61ad439d8299052e178412292c5850e375a740c3131d024b8c96252f99d0637741438e6c9d03392c10c8e80a5ef2d2c130896aa5eb29e44b452bd811e4af2960c4eb2582073a978c2b71f314b060f492b703c6442c8aa92f125c20c4c18c92c100c201fc02292f3a5da39ea978d10b0c763a7493c8f7d25df011403f510ba4e600fc95e863b007e442a0acc15902c60b12976c2251afd4b066c082251d014a7615b80e4a4f349e473d83511b1113ae25484a709d64a7406084eaa4fb059c15950c380964ac2679c54717b9250e6798e8a89d713ac4a181ce9cab37942c18de69c87174c7d490b69a3f395410b8d8899e708647294ced8d5a1ada672c0d51a3d1a2e27a921d0d1614524a1ce43095233b426e89430af24b846798f8919ca25a42dd85b9129a4a944b54ce599ca03b49148d191a1708646854f8992c64b82679c4dd1f120c6c68d49439ed21264861894319ca0e140769297031a2784534811919e5430e7b4849912764a2c6724ced9c8612ac25484a70c7607c493e857b25c2076c006801700ce018c03590c3035233b495e8d79844a08646bc527d83e215e493e82551ed224ec75d849919ca03b47fb9297252734b468d494386f2250a93ec57903e2075c1288f1b1fcf33b410c8e53063e342a721d2b709ba142c131826703ca390c2bc890d11fa22e432281330ba6179439986b524b609d447f82b9121e15042dc8e8e9c874adc26e826709521314253857b2582161489d8fe71a3249f47478e430b764a4a952c63725494b36966811d233d4bae09a813316e14b4e2dc9148a44716e49114fdd844a35da275c4eb039e3f748f592d29d3b068c74e8256a5d3354c6ad830f1a9529e653c8c3aa5cf059c0ae82c4a5a7138427684a70c76126422181dd25a615e49708d4506da4b8c0d4814d030a4b941c8891f11c604cc0d581190152421c0bb52e5919609844d352e380d2103c18452e19276098458f52d38952129c2bd92d325bf24ec1bf8bb09e7b0bcc79e52dd8276107a7eec1cf09d647ac7ee52db8d5e19ca7eecfdd12c624ea7eec26125aa2d0c1cd8b1e9f5f3ebc7ee46b38d661cf296bc11f1c3124ce33486b90e6e24ca95fc5ed22013f762bc863b06163f7400b92be9267496c0a282870bc113ae0e781dd23d6098c13384e109d613b44998901121a22e447e86450a224b5c09985d30bca243c39982b90d6a23fc96cc27524b524ce2bc92d906fa24ca96cc4e109da129c969c57925a54b5e2a085b90db2357474f922f1e6d4b562bc8f68a5a735141818faf8af218ec2078f1b002e03647d752d18b0e161471d52cf823a16ec71e85831c7d4b3608e85bb05211b662a085b91eb1073e36c81cf00da4b2e4c892c995522bbc0998561258e05240a3914b035604745748a1b15b60b0c15b8af1156e105c31f85ed22022b82963c5d30cca19ac35a873b052e09d455b82b915e24a3631f85b90bc1073e36c81cf258e137457791eb11ee339494680ed1a354b1e0f8899115de2aa40e991590d76) (ReplayFast.packedGroup 6 0x2ca29cbc63f0b724e5623285472727184491ed23d0e914e4603881b1028e052485b811d026a4ba657e841715f52c6658c8b2315ee2c2424585470c7e16e458e474f96022c449c7813324b61af45a385470bda1d3c31f92e8a71f2c0413a8b10a71b18fc2dc93898a8e11940bc86770c214e060528a10952b2a540e7856d01da03ac1ca938d07224e041bf898aa703073c28d85950a9e139427182cb0ada4e242b68561017a0adc0c6849927014e361bf8ad2a7134e249c5c5b915954e266788dbb03c6363c19c82451b8e3e546cd5157a306455a99fc6b5267d4e1e00c80dea7032bb49b6c63f159e2ad45539367891617b413a90ff826643fa99fc6bf052609141504a95839e4cfc2b6856f070a2a5299fc56f15254c662dc9318a513432467d4b1d8ba64db22a4c7370a91073e58e9289039e12a4253938126ce15ec4e9933f270b0e344ff5367a6ce4e029c1c2b90ab54e0658e92891322232c972937d8af227841c289d2a513073c9a09288a6f3379492783171a594a26944937d04c62c749bf93678af24d9c9bc537f93360e644d2537d839e2c744c4937d0732263c99f838313154df658e8989073a22da9bdcce521354de62ad81cea6ef046408e8a6ea6eb37a41108d76a6e703ac6bb528782324a1a9b8c5d30592158415b82c3173e30dc9b7c2750bda18fc87ed0fd24b54c162b082b7058624ac4b385ed230616e4982536d8bda460c982535f81ce05c283bc2c920ed4d3694d8aeea5b3395c10b8d8a9fab3f5482d4de5a49a37949af8e8ca527016417e9227a44e01d2696cd2d25254b5696c826116064b5458952d9923e24b496ac13325b12c769a68b1ca59316e47c4c63f0cce19ac396873b1d03182431685e0963b2c7474092c91f123a0496a536b91c6098451852c9958e4b2447b5361a6c62e2a740ce81039d4b1e5778aa9143604cc96391eb83564d82740c4a723d63a0403e855b05864d9c9b4cd27017d4d9e15c84a9094e15ec8f580d103c63a049218256a6cb085c6bf533f894e4cfa9b1c0a926894d8608c8144a6bf0a1c1448e6ea6bb16e4576533fa3d64cfc01f8e80a5434a849adc26304ce24329acc62309312c7658e9289a69a4a229abc30d1cf14d565519351882e2a929a6c1cf26833ed424c52a3a5464a56131826711f94a2694492d522a14a261cc92d51d75454694a826304ce240275dcebb04ce099454c4ebb9212098c47a4b1d9d76073c25484a700fa078c58e933f0af64d042ad46918d2207ea58ecb1d22a22b245eb8263164244ae2bc912aa2a32c7475d934d04c60e645a281e300fa4d4258ecebb00da078c8a8826325122d5403e9331163a4d4606893271d014cc609986452296161c95dc66b0e764a0a5aacaf716b615e41c38b54a513454413186451d7601b40e7851107324a2409992830e760e0c335814903564aec161855aa57728bc2bc8a66a5130e641318b010af20e0c5b251518c8a3aec036838f158a2a7c0d9858726613aee0e784e509ce136c0f891eb1d764a241318267121a4d4449e4ebba2a247ac0e784e709b607c40e986451d764aec13389130ba6456435a87330bc216ec2dc8935127e4d4e23a8498a64315e49904ebba3d6073c27384db03e2074c27284e3095636f42888ebb04c6099c47e93518af2075c78d8d44a5d316e43044ebb83e24a8c475857904aa075c0388f1b1d764ba468b82851a8145468f581cf09ce136c0f881d322a24d4449e826715914d460e784e709b647ac0f881d322a24d34133839912c94d361cc8aeaa2a34d348a88267269f0e4c49c51518c8a23bc1cf9150a69b36f49a68267073224729a6c39d11d54d2e08c8a70a68f04749a34b87970e4d2608d93478b763e2a5c3cb57170e4d160a89336a2c345841505343826a0bcc7db8148a6833fac83d8ce5017d4cfe06980f51a4e02fc83d855a85e704d4179533d8266496a327c65d0c9d456e4be915b13f14cde0999335823243b298dc5bb14dd10165c08a3f26362db2179c2f30ba21012995c72d0e694be609981449bcb49346f2524fa49e4be2876c1ab21da051298dc5bb023e3e2e6fd82151bd1373e235843e9b7b144498d4d8d863a0c5c73a4943823205e22c4c5b917b9073e0e785890442088c4a180e1094e373c7c582430af209bc3518f810182078c92a932b1b1a07ec6de532b83c601f4068932799ca45ac05f52dd80b240848ec4f8b839e162410a8223128612ac25484a70af6034c9958ebb1d0201f425484a70af6034c9148f8b1d6a0a0c6fc4dcf8b12073c11082150446250c0e3863b266a4cdc068932703c63a740d492dd1b9d4cee37c813ca5bb078c03e84af095a339497f92dca64f071c99353378b12073c1108215044612a499b5339808e3e2a99bc5871b9e48a4767533583de47aa999c45f0c214b2e08c815121b7436c0a24589a65601b42c492ca9f53043c0d44d2781a6349a2c4d32b0b1226240368ac9153e19142e9813326662b148a585871f514cce4a1932b03de01f40e781c725fd4cc62e981331f553e9e7d381488b134cac0f7894300fa073c0e3858925ff4bfc24c458992864cac0f7806d039e12ac99880d10b114cc699581ef128601b40e784ab0952129c2bd80d30b133aec2c48399131d16262c3858907323b545758283050a052a693c08f0126124c97183709a3b34741228d269503)) (q (ReplayFast.packedGroup 6 0x418423286cb02ea2b940a693ff88d23f2a1f1c96f13262b242b78577039e14742b98add0ab24ffc15b82c315722bcc8a385ed07c54ffe56e8993023a04a4968496f92de261e1c7898892df1fd44b786450ac2261c15b82c3082e0e3c5608a9f15964afc557498ba2ee4a924c3c56f039e15cc3fa896f0ab2191420b838f130b284456081ab023247242d885b9254a2b2a4b7c6450ade15dc0e7851d0af2501c4c589851312263424585d30b7614442f087330e6a4ffc356896f0252047c71e828f0b8e0ae44c35407a64215bc2bb81cf0a3a15cca03855905d2502c16185c7259e5036068863b0df2061c92f8fc0a81719140949287281614441708e20a8172a7c50894098266174c0d593faa80f15e455f8383159950162dd9403823e02946bb5401826e1caa8fcd1f905e54ffe2b082b70586261c8c18994a7fb174c9fd811d0b7606ac2f088d10e6a0adc356828f11d94fee08e85bb273d4fe67fd81f0a7ef3fec07c53f5838a0b742d684c28feb15e43fa93f507062b3a9fac3990fe94fce13d85ae8feb15e4562838715791e3e3c7879109851fce3fc87fb09851c163f987f50985100e2ea81370c6e18e438286b90805413e0d9811b209e40ba9f8ce7f062239e28fcc5d10e0647e29f6c3b50841052e08e814a8c53070c0e0927a829716ec0a545e7a50e263408f896e8807100c87983a304e616ba2f1c5e70c52178a9f5c6210b8d0a3613a85d3051a4fac355819722ad4fae14686ab0d5a1afc39a82a30c4e177a9f4c5ed247a18229f2c27522c14f661118f36a72b174c9ca51578d6a496a478c5d322ad15262dd9298839f073c9f288f10a92073c2b6854f277727941bc89d6931f44cc4c75375931215b49dd4c1f812a0832478c1cf27d6073c9f281cf0ada15249f4849927da23c4234847727ae0de453680a916e923c60e7856f0ada152447893e909323fdc26d84e72496129c92a93ed09523a6460f93d906f2301c2dd8bea983f2f049f7937496eb29b45b593db17f529ee53d8b7527b6307a9ebcb6117a64f5c52f53ef97be16ec5e053ed8ada2b2c1bc8ad4a7d3073c9f493eb8a9e4f929f4c549039e15b49f38bd906f230029f3c38d06f62ed29f2c51b0b294ed688f8296a4a711040d084148e9f2cb41bd8b468a93073c28d81cf0e9e16549298499088615b42a48417276a4f8e4f1837913a94ed6253856d060614ec31f85b927b218449da89cc8a93073c478874f24a616542738499088615b42b784a7249649542a489ed13aa16f49ec45498a7618fc2dc93d90c2226b42a48748a7c316e49e5d3cb25654f7e30593dd8cee05d29e5c22327954f6627284e31e3d4f4e2dc85bd1669494e0e7851b24a54f262de8e3ea7334e643a153a7a7923dc2959c63f274e179a929c8f1039e1d3c24c8ff7256615b42b784a9094e165429d84e709ca492c036925524a64f4c78f85bd27b211a423b837916d229ac9eb8bf8a7b7054c99b53d986f22fa29e9cb5f27b23a649e98bbea7b311a423b8bd114ba4f5e0a980a9266d494e929844327ab18fc96485b9028e184408e87490e6e45242f085d316ae105c5ac4b2b96560de459053cf960a2cd451993cf16294f4e2de9375823a3e2c9149374a79f04cc0a880a9023643b23a7c74f039e15b49e793d193be0de44e853cf839e1d3c944c56d22670dec1c689c88e9f4acc0e788f122661d3c2b6856f095612a4253851b0b2a138c27384e5249649549448bd706f22ffa944c63f0b724e2478f8a5916b60adc105827d27562e223a7c56f0e9d44ce0e7913325654326864917ca267151c2b692892265492e07b80cf24954f362a3928906f62caa944c5b925114f2e7b88219279348a472b43e388be0b8408e85bd0c1e0f8c380874ca78f117c2de8610928702a44a14ec786463b1a3a7c603168a1d3c31f85b9056e4e245174e818b723a029e2c3e508814f0e35c8296a78316e49d952b3839e4acc9dfc56d15a60de456453bd8ada4ee29ddc37913154ee69dc838d06f22b3a9c9c3e708294ace0e7851b0c0615b425393bb0932110c7fa85950a76139c27292b30c7e4e4c54f53bb839e146c2b684a70b2a138c27384e527724ace959925524a716e478fd2531e6a0c4c78f53b9958a0dec55e53b786ae0cf41a78f271fa236ea9dad32b22914ece31f8459036630fe7d9862d187d4a2631f845903664a22999c2151a554ace6a292b303e1366631f85b7266513ae6cc84eaa75b06cc2d385b70c5a441a83cc47320f12a56038934291e3073c28d856d152a165429d854f11e212649d693b1928a0de449e53ad88864eb49d7c94706f224fa9d6c63f0b7218443a487370bc2174c9d4c91506f2244a9c9c5b90ba64e4a9d3d32b0c2123c62b6913d0ada23c49d493a70c7e16e49d68941122a174c46081b3187d4eb6245837b123a174c98253ab83ea09d475b53a9a74a4e9c31f85b9271223041bd88c8a74f251c1bd8966a74b23849d1c37b11b523c6478837b11e94c1e0fa9306a74306ac08c939fa38e17829cdc8d5271302a408c9388a733174c8c1536f8bc2174c45d4b0b891604cc2e9936e952b2a5413081cf0a3615b42b780eb0b2a153c5938b0b133b0dfc4ce4b2786fe2caa585c56f0ada4e642b0939b056e43641bf8b2d15f22c2c593863f273b174c2439076a7370dfc5968a2702324e329ccc39506fe) (q (ReplayFast.packedGroup 6 0x28746bb82451bde078c0f281db03ba342471e80551bd2039c18f8eba95db23cc5668aa315622b96245813301c52876a0188e887c3263c2b6856908ae0f8c09492870b8e152416283e1053603848988dfb04e21a8c34a90011c663f446bb80f92022078c37fc2451bdd0f8616285490b8e4a1c094898f07c6073c1f088d1143e28340d88a1c87c331fc640856d0ad218dc31c81ab15ca2bb447d8a9d15be2ab40638133028a199433386b50cae1bfc92d814d02a609cc1598ae70b5e083404e843f0746110c1f04aed835618fc50c88eb15432a841c28a9e95cb15ac2b490fd226e287631f8a198266174c9cf498f88ae4b1a389c46f1f9511662ae8594888f111c22b89910ada263a223c45707c6286454d8aef15d60b2c2b6848503662b4c0658aab0266111c57982c3057228749658ab8888f28645758aab0266116456e864303660f8c54d86370ac22ad450e82b7157209d42f69101267e2b8c389925720b6111c57244598c86116255ac64302323f8a50cc45707c6441c5748a990ada0b2c567848b01962a9c0998aed05860ae450c8ab50356054413a93030cf12bb654c82cb0ada2bb431f8aa70ba604cc2b0935d26da0adc9d08a18a38f069c07b510788ae4ef4883519f8232471a89bc7e50fc640ca883d107258d447e0d380f4a22343f457392e71f95441e16193c115e143f63fe87ff098540be32388f09f1f118c9ef49878c7e3e3a22bc457130d3e3e0d78c3e956715d45594f77897615ea55dc1511fdd282e31d80f1016206040568f8e88b306cc08e84552415115e1f1856108ae2a6c555813315760b0c15b8af31572451c32085ed04ea440499f8ae30e8618349e3845915ba105c575445794160f8c22b84b30afa12e42bd80d315763ddc24c818d01e93dde1f1857d15760adc161864507262a64576935d156a3f9455385ed04ea04cc304933f0e852b5e08c8275028a447c92d4abb94160f8c22b84b30afa12e42bd8ab381a603dc07a803f26d11fbe0d981330c8a04642c387eda576051222bc57d039e115c3f68aab02661fbc16182b9143a2ae438d81ab02322acc95285b1233e0a3a559c1510b922b7492084611fde11ac88347ef8fda2aac22b857d039e15846548af30c821fbc8a3940715e6287416281ab023211944c28ae502a64f74888498588d245cc1f58e368fdf1fb40e785c515e615f46548aab15ba16f408e86491eee04a415b8ab9228e09d478c47ed88ae073c3f682c3056e1714a0786450a921fbc09985d30bc2191439987350d6a1cb492d827515762ac429f93c68fdf073c2be8ca915462ab408e845f0a7e19240c58f568fdb115c2be81cf0fda0ae438d87ef254a16c420b8f23079a19144c285110bc61ccc35a8ad724b609d450792c315652b5e50692c326a91fbe0e7857d08ae1fb438d82b90c8a15842e4928702524904324846b0b762a8c558939d15ad1fb60e785c50fda19143f78133205e06ac08c90fd028a16e43358acb0e76144494150fd8ba604cc322939f023240be1c78a108fdf073c2be8ca9155a28342dc811908ca14fc32483f31ead1fb60e7857d19524a1c09485490c9315f471f8583205d115e1f181cf0c6e158422b87ed05860adc2e2827d0fde2a6c5758aab15e62ae432481330bda09d4880933f15c61d0c92b8ae5088e161488847ef856e0b0c1f185610c8a0e4c3f747ed88ae15f41f181cf0fda2a6c5758a1d15560b2c24281b30266046487e82b91572054413a9137281616c414786b10d56067c35a8249052544de0a8844308de48fc883cae50cde1afc88450fd943a0464575864915e63f8e22e930a8fdb282c1f187ed1532286455381ab0266046487e82b9156a054413a925b0d7619d4335913702e2050c56780a100da3f8a87ec7ed1432046455385d3026606ac322935d273d38560238124995314a42ab47ed94161fb456cc64511e3046422d930a8fdb2834998806d070e03dc0698a1288af0f8c0e7856108ae0b0c15b85c304fa1fb45758add15e62ae42de85ed220d1fb632287ed0fdf2a6455a8aa715da4d7416582750bda04cc2e98ca921f91fb60d987ed15be505455647ed890a16e49d68aa311e22ac222bc7ed15d62b7450e864908ad1fb632281cf0b924a1c0948ad90366504c3f68a15282a28323f6c2b904fa191431b930b08ae110c3f787ed15462ac4312827523ca161c70a4ad995b22864a048aa6a82b04cc2e993faa827504c56f8457143d504e0d993ad187e2852a08c5332451502e38d9240a61706ac82d87170e2a19a4338930b028930fe22e85b9187d4aae8c185ed0e86182a951d171035145462319116a05f38f47ddc4f90a393aee0188fbb20491c6e294855888af06cc08c904f08ae40bc0cb871a94170f8c9508a0b1d760e648a84a0ba8160f8c95592a31416503e23b8498a54704640d592a3026619140a2866b0e764a0c2889150a48f15d49234a0b94160994468540b87c6502c95592a10c8a4a8c09985d327fa06c49fd540b952e099447943e387c615bc2bc8ad106f22b1a990cad107022b1a54ac1b11529418631f85b70bc13cee00a8023017d25be1dc8f3a8ff715e431c900d0feb46047ba43e38fea4c84314856f0ae615dc2bc81cf0ac225bc56987fb0fe62aac4c9813307c615644c58af30c82418450e9407856e105c55c92bf15c541860d58119028a) (ReplayFast.packedGroup 6 0xed42bc83e126ee04a46de82b917ce238c52d8a3f14de292c85b85bb220a0a3a5f3c2b926ee126431180bd1fba35c40998be6a02319a42b783b5150606ac5ea857917fa227444f81cf1f7604647b48b7b0ba604cc0a286650d6a1c0c14b915905e609d40e98c21173e49ec57682070ff53e6631f8f9897cf06ac9668be69fbb088c1108d7497cf25345cb8be70916038a6b8d377123e28fc5b680a30b76500c2308ff71ae13c5651f8b8319f718fc67d4dbd839e32a41f093770252488c2e38a611c7e3fec7ee4a618252171c493cde9044638fa1dac927076a073c2b782c319520adc0688fbb0cd215cc1f08a610a2203dc5b7c1e303d249ec921915494c30adc16186450af2158485083f997122f645ad8baf058e4d9a1dacf15124e073c2b78fbb0cd20f841fc8a6126a6144415c86290c8a15cc5b783b51b7a074c93d8aed248607a48aa43b5905245dc1da4b6f8a220ae431486450ae6187c1da8dbd03a649ec9218fea876b15e431b863916ca20a48fc900d16de46041da93f294c314440e7856f1f7615e4094871b19ca046408e838314c133961f081cf1c76088c1128e551ff635ca51dc119023a28ea1fcc2b90c5219142b781cf19ca404423a871b131649043e583f9200140462bc86370ac218e45c4885716b62ebc80691770ba6122c83b8ced17993396314856f07c2073c094871b0a860ae42b9857719ca40045228a5304ea047496786d51c2d400608c92d099cb28dc5ab811908c233949674f998356046c2db8a189e2b0e3c78a4f238db20fc424c4f159e2a073c2b78ca9124e3eec1f08f23058a18a42bc8637200215047cc500190ce4f5c80684691fc70ee48b94f998c8a16e49648f990ba6178439987350d6a1cb48ac8609229e074c2f5844324f62bb47ca806d262e051c08c8a569f334e2451b4f238252171c9678bc114a615042dc81191c7d3c56322866907c23c542888f230a822dfc5438133250606ac8cf4f23839e19a432289271e2a14442b78ca91f7615e420f8f231eb216e41c18c009e470b140e786290af218e42e284bf230203047ba81e3040e49ea78acb5b14b22f642e98133035604642dc939e9d770a0c78a4ce59fee38da493c1cf0ade3eec1f082670cd215e42b08ce505860adc6548f23281e099c2e3892712264aa44914ce58cd2073c2b78fbb19ca0f8475d82b926a6191413381291fc637e60998df91f32235c46e925b0b76047435b86ad051d3f8e133891311aa245c4888511035604642dd81511c7a178c30f873b1c7619d411281709d7719a40e7856f1f763394654864507c2099c2bc8ebb082e40042e98fe30a8216e42f087350e5a184422184989fc7191449f89471fc6256a800c6451226245448c8fe38a2247e275dc2670252171c96788dd02323aea7dbd00d0b8a0b7416b83fe9f3b174c24590769f3337e413a88d6924f174c13385c7124e254449885bb259e150c13a91031e31249e32285410b7233842f087330e6a460c39693c7124d3c8e1618645128224744b3848b0ba615049824ebb92a204a42e385410b7238fa6fcc1ab0266174c08c93fb028a249c332827522ad339632283e104ce247447081ab0232339267dc5b92711339609985d3028a286433285b90d6a259c14b82b904ea24aa334c6690ade15e467289d307022782676c46f07723f242d74ce58cd215e41cc838713912bb69fc8fc095c34fb420a46698cd215bc895466995da2b840688647036615bc2b985790c7603047f5806d03c649ec74e8ce5041e06a48b582b9026212848a586690e2e416c22e8c0507022f725aac5bf08412bb6570849504860304036933107322d52573c0491f312b862bc856f092a3da256acfd108812b3611182151bf1287e8278197143d2a86238896e943f046c81a49338266174c49947158366190c22a905b0e2a1cb438b86af023a16f467d82230521287678d93f508291b562d185cb0986009c36a4a179f6e500250acffb2495284e7ce92828d5734b418a924e8a9318742ae4457877a16ba1f0c3e108ae4dd44c843e187c2115c9df8aee888f04cc1478275267e1aaa1f1c1dd24950f8622383e1281e111c1f083e30ad2073c161855d0a9212640c68a0f8b2a23ce0f780f88a930f841f182c30ada152456a837f11f515261f083e3058615242b6863f11e6283c0c981b127fa23aa507c8f30c7e04745078a1911d5283e08e8a19154123ce566837f11e50f8e22b83e2931f12cc25c857a87c72b6c16182b715e2152455b85ed023a117c80a87490d5e0a3c55443e1888e0f849a983e1088e115c4c7856d07c628445098a1f0c7e16e420b8a172292283691b82f287c7111c2b481cf142a283c08c81ab0ad615b42b483e3039e283431f91c914324d4250ac4990886105c2ae8f230b2a07bc07c80a1251d283e08c856b0ada15a41f181cf0b7228360d58a9d15aa2ab447d82cb0916032c0998a0d02a619e432b86690cde4d7c0a14a0d95ce11a4888498f94362bc40d5863f0b7204648e4841715c119de0ba867720290f861f082b9250e263c50a8a0d141e16ec09985d304ea0a3c6768296931f111c1f09287131e06ac50e84990886188c2ca850b03de03e405081790ce619a439b81450bc604cc2dd8aa2943b111c1f0928702520f8c4c785690572082c2b5856d017a2bb42dd8a1d18ff4fac24c4a1d9bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x174c9c485e114521ccc15b9183161915ce090864507c2098c1c98b471602174c09985b90bc21ccc35a8297271e0adc9d08a2e84df0f841338263254223f413782c30572234c50b88fe84df0f84131826711fa04cc2e98645121e16e42f0890f0a8218dc39987350d6a1cb414b914f0c1209cc13a84430bd623fc483816705664c5c29990cc81b3005c06c909a8317046c230911c824319a42b785730aee15e41f081cf0c6e062c36c82c3195209bc31489fb02421ed44f089ff140e403420b847712de274c1818b1f13f20cbc2a388a2824327ec13786290db2073c2b782c319520adc0c586690ae615dc2bc83e10c6e158409087b914022824806841708ee15044b789d506060cbc3fd412187c227ec13786290db2073c2b782c319520adc0c586690af218dc2b0898b082e11dc7dd8c2902423edc4b786451e4614444e489ad13763e744e749fb839e1b641378b790ade0b0c654818b0ae60f842e38a61140a281c911940d0a8e27ea530c6d90586171c0e7826f16f215bc654818b0ae60f845308a0913da50342a085bd13f529861f086d90586171c0e7826f16f215bc654818b0ae650347dd8543180a16ec4fdce8f042a08849038dd2931719144ef90a71406270424585410bda26cc9cc86088db3062c334856f07c2073c13786290db21ed450289ff12fa27ec20b871b13e2262c2e89397140d27ee2b7826f03161b644be8a05039e2de41f089eb0b76047c4fd82b9138602a423081790ce61abc14789b493f70f840e78ca914c11b66137818b0cd2073c36c89fb26a60ae431485790c6e158431c8a010f62277c4e08645201a45dc24589b30ba641dc67689f693f70f840c5856f039e04a438d89fb12fe27b408f854305d227541708e2293f709bc36c818b057204a42bc8c1d039e15bc7dd871b031615cc1f089fb0a222dbc06049fb8c521e7c4d689cb1376403413a85bb023e150c70b85a30c911b661378629031619a42bc81cf15da300c36c87b913c625fc504900d0d96308c4fd46d984de2bb40e786690316300c5bc862917ce1b64614c38f13ad1b662bc86d9183b25cc1c189748db30f842a081cf0ade3eec6548c1d1852144436c8e8b0b8a168c75d4c298af227243cf900d0d96273c611d2e727fd30761f08e5504424e32601c57913be0e0c4e84aed831604a4601897f13da047c5764c038316073c2b78ca91f76171c09483e11806301408f897325522602602c9cb255227ba601c5c7039e192467285b90a224fba5c9ca0b082e27aa505c1510b76047c14792db02e109be2b7826f03164df4465426f83160f84133826e8e1311ac24c46b38b76047c14786b326dd09be2bc88c1070622fa0c5c6690ade062c1378c350e120b0c85092f48e1315bc334818b04de30d42bc8c03091622ac45483e1039e2a240d58a0b02322de45c982b90e362e944c5914102a23054094817108c219bc3848429186211ac71b82231bc52e4e2b78a890232073c3348c3507c232a461d8b93082e309c8a08465026a44725c9cc3b182a16f45304b799ff607a47e04a0b92d22e0497a813302320ae40718ba491470c8c79c47fb8c8243943fd82c9114612242ea91010e3e427c5c948a397e23d2460e47fb96d22dcc79e8b788243034431d817f02424ce40d48fc100be04f2137c669031609bc60281cf07c215bc1618ca9214218a406882b7058615e42b08639114630e45d0900d0a8219042f68b7d220209d46118a0b03d21fec8c080ad04f636bc1108e70980b073c2b782c319520adc1f082670ac225944b6892f0a8219042f68921220209d44ac8417129e171c08e85bd1e32440c71f426f84de062c2bc8c05023229741c18a6a980b073c2b7871b1f764b445f3c0d10c764ce437c812500fa3f02576c56f039e32a47dd92d084df0f84133818b0cd2073c4b288e5124209bc15c892f142f054436ac275076b046409981ab028a4cdc33382210d5a0a2a137c8e5023204cc0d58579128a15bc654896d0a8209bc20b893d12b205142ea8a1684df25b44a781290b8e4f220c5c669076a09bc36a90a1031528369758b8317ba30145d38c2904ea0bcc822925a831719a41da826f0daa503c1da826f07c215e42b781cf058632a433486d50ae6171c911849921b2062c1978a0d023a25345b68bbd182e42dc2a38f88941b38fc19e8e3292af4bac5068aed036224b44b5895716cf17b431f910095db051450c86670c7e1ab41478ba6941b247c5c18b71036218fc8e446d58ade15e45fe848b16f61a8e099937084df40440e7856f1f760ed42b983e117ce18a436a871b04de0ae44c5801500463cec2af820f09d509be2b7857907c23c542e9826f14b629a4545863f0b72105c2f08a0d14ed09be09982c50486038413786a31f02073c2b7871b01a215dc1f0863b035604640a286650d6a45640e981fb24f62bb47d7820700fa07a47cb80bf1fba377236acbe70c5203841da856f0ae615dc12183e1039e4ddc0948dbd05720ba413786a31f022d9c52d8a3f14de292c2dd82e104ea389436a8e0e96cf15bc2bc81ab1ae2413c1bc8b66a09f15bc2bb82430ba604cc0a286650d6a0a5c8ac81d303f63ebc13a8e1b05c22e5a6b8d36116b92f9e808856f076a15e41f08be7082e35c44718a5b14d22a5453b4d71882e4bac0d58119028a199c33884990886250a5f3d0110ade) (ReplayFast.packedGroup 6 0x1b642a387130b8a171c2d1841715421814227891b260e24a2389c3e1039e1fea36ac5b90c7e15b433b939b0d460de446d467792261a8c46c46058c7e16e430887490e6e4a348a485d3123115de1f083b504c209bc090896b123e174c351928d26d61ccc15b86b525a90ed62b083e1024205b413783b50ada181415b8b190aee105c33b85d30daa4a344878b2d152a2cf236ac73b0e6619ac35a9391267a09d447f467791fa2be454a8afc8aef15841f0812102da09bc1da856d039e181415b85690aba2c642e382e90cee04cc2bb890f166e06c42dd82e127b24b322bbc57707c119de09083e1160e15de31f85470aed18162b68605146a234c5108a270c7e06c42e9813327f628a45128417152a28aa302c56d0c0a19dc351c119035618fc2dc8a188cef243c59683851645181647e8af9070a2bda224cb0708a62bfa1dacb4b12162c0c31f81b10ba604cc9fd8b3319f64dac15b841716264afc59c416d82da0fe415c812f0ada0b0c22483e1039e18dc31c83b5147a1f543eb8a6714b229242e9827520664cf435d86b70e0e1b04a00910914ea29f48c08b55077a4fca1dac119076a054436a856d16ca0de45ad43b5835615b41658b51107a20fc5c881332066122c06581450cca195c0a6815317361c4c210416d8c8e04841fc816d057204bc2b682c3039e40bc1da8605026609d499e86bb0d6a19ac399914b250601b428586768c0b15b451c8381146d0ed65238381148905b6097856d07f20f84224826102da250424580cb05860f8413088e103560b2c15c892b03ea054448e813304ea067c363829e82db04bc2b683f905860f842248261205e4e8a097c3f905860f84224826f057204bc5418b9f03ea05445bd8275267a459414f412f8c8e06cc24282b9058615841da86050ba624cc361871720b6110c0b68a4b03ea09d483b933d053e29fc35d814d0e0e04bc1d183b322ce29da0b6c1b30c8e24cc38b905b08861a6409985d3090a0b2c08c898b028a16c433292410d6a14ec8ac933d048a0924142867902da08aa302c64711e228fa1dac64703660ed42e9813327f629bc50b8b96876b28fc1da8b6c87f31a8c09084490c0a0f840e789c9056e15b41f0863707f230045bf8bd91746174c09981f504ea4cf435d86b70e0e1b0417982a122120a7c6128627185e064492b93fb18250fe609086d90ada0f840e785610c7e16e41fc8421104e261401384bf105220fc14089e0904f07142608827107a27862e293aa930b16e431f856d0ad218dc819855d15420cbc4c285d30bc21ccc35a933d04ea0de45c8498596a22d945bb81f5130927262b68569059618dc16289c917b22a1c45288a718022dfc0d581192066122c0658133028a199435a87030cae4cf4179814d02a609cc6128c2f05660ef4866844093930b2c31f856d0ac216e467d8a3d0faa1f5c53385d32066122c52c85e10e761ccc38386b50e3a0bcc99e85eb14ea09cc53e83bd22e63fdc6ab4677942a03e2229c5eb08a6054c33b498b823206ac2f0939f0e761cd40cb86750d5a05c41108290930b151c76346a38c0a0f84224826f0242073c6548b7b130a0adc35186d9173e07d47f28c9a930b09bc61b85b90c7e0f849c48a828c0b40bc224826f024218149e0856d27cd25be433838110ed181632381b3090a0f840e78561195225bc30282b70db24f045c18ba70ba604cc499907727f61c5c6198c1720b611c47e48353260d181632381b3090a0b2c54585b9147e174c09989331432178498486990e2e1c7c399806d20b6181435a80f922b24cf40508245050608aa4b7c3e104c20b2c2b088e312d60adc49685ed25aa4a0448f474f814249ba224c449058604841f0874f145e06ac08c8b0102660ae4588938f02a2496c35d86b70cea1ab40b8822105151d3e22482c304de04848178a310ada0dec51345739bae08646f34449824209bc22485730ada15843a78b47145e2ca431f82b709162c4416385ed16024e3c87f474f824209bc2b9856d07c24f343a7457396864f045a5444984de04844b7816b02420f840e782c50ae606ac224457399f62d1a224c647076a15cc4c38817102a40cc08c930b088611247f18b4092df2d0c55a8b4a920f04cc2e981b30b7203b498448a388ba3f548b44573966e191c61f43b58c8e287a137c57302420f8413182c3057209bc5198b1502a21b54582426f8ae604841f0857d039e09bc38d864505720b0c13183b51442288c2e9813304ea496c35b86b50d821ccc88485e1145a16c42359240876b06ac32282c304c604641da92a50b62105c50c8669a3922bf21dac119035619141318129076a04cc80081450a164aea1dacafb0a8611842dd8e371fee38fa137c573024209bc16183e104c60ed45178a21266201b41c380f701a6289a1dac2b907c2098c56c8b1116024e3c0a883b48ae704841f082630afa073c6548573169a15043208b0507262d1433488a314660b1423281191286261433a9311167d228e2b082b7082e2c5495f8b3a8cd304845a683e1039e2cd49e985c70cd115ce09083e104c615cc1c78b228ae704840e783e10afa32a42b9864504c615042bb8fbb281e19142dc8f230a224e24512457782420f840e785610b8e16e467085770cd319a415b86d90ff73b4410a82171d1e3fec6e946d98a66082a334c129023a38fa2bbc5b915f6)) (q (ReplayFast.packedGroup 6 0xf8414989e506f6280a149c56d226618fc853897b272a26ca137c98712e509260e78121076a15a42b6812f07c212642bb84431fee157448093ba82db10840e78121076a15a41f09131083a246c22c412f825e0b0c124412f825e05b49a9824882db0a4c097c24902da09bc1f0812f05722a245c08a1717490a4e137816d07c20a4c5448b81182a04cc054818a8527048412483b505721b640e7816d0e3609bc09483e126ee15dc24c84eb08864fac0508f8b080a04cc88e931a8493073c0b68ca908920b2c137812107c218dc2b08501056e1b6438a882707f230d461d8b81174a12140d986430bda04cc13a81f522020a8461386c30d8e495c35c8c3105260554124819e904f0ed41f081cf104d1c560b6826f07c220f41fc8c3518761c5460a483d8242140415b86d9076a073c0b68ca907c2209e2bb883d093114061da82c5039e05b465481211f76140425884b90a660f840e7857709d6209c07b81f1019e076a413c637104d14061f081cf0c6e15dc89884eb156615ec259850103e2209e03e80ef2562442a0b6c827058605b241ec18d09d505b61f0816d104e0adc09086d9039e0ed42b4891b107a15a40e7855d02421b641da856d07c215dc2ca84eb03de061c07b81a7019e3c6c4c2c639083e2614570841504fa0b74355885d20652676994841e907b073c1f083b50ad2209c09082b70db2246c2104827904e20f40b682b902420ed42b49131039e15dc9a9856d07c218e420f899d0b2a13ac0f780f7034e033c0668f1b017e2b84933499da6a6107c2bb856b0ada18dc31d86391f5a187c311924b230a01f492a899d034e102c7cb83fe933b107c570841504fa0b741f58de5249e40f4189885c930b454c20f483d876a0b140b685690242073c89889850aba16540f780f7107a107a4c5ca6b14ba0e045424985839e15dc2b4856d07c2126422c84430aba13ac050883f0232447409a813316e520fe535837914b9209e21083b5104e04a40b6856902421264898841d0886073c2bb934b0ad215ac2b683e10c724fac311859509d607bc05080f7034e033c78d841527ea1aac52e883f16bd209e2108569104e0ed222cc569058a20f407b81ef08b120f62b4856b0ada18dc31c81a3034e033c50e82b282db20f4161816c9287007c09349298ad615b431c80f524da03e40d380cd24aa1b5620a82dd125105b61da816d093220f49a981cf07c2048415c86d90c4615dc27580a10b2a188409485690ad615b4224863903de107407b81a7019e3c6c20a93f50daa1aac5c346d58d56291451b86d514a524a62b6863b0c7240cc09d91812545240e1f883e51aad20f6481883d0ad215b41da812107c2073c0b684990aba110c23b8ff70aee2404536837914bd24062dc8900920720f42b483e1076a04840e7816d093244c474c8ff71236240c5398577268d246e24c818d0aee1574275490389323fdc221856907c2073c2bb85b90aba24062ca850b279520f62b483b502420f840e7816b07f212648988443107a11a41f884170aba165428581eb09d602844808a7b026a4a3a480c56927c20f82478c11908a511261378121089223c451882c30242112413781cf0e3623c45188b4907c22d2c31f854702da0adc36c8b130bda16e438986090b8e1d2420b873722922ce2478c26f024211245a483e111e22d2c48080a902da0ae45898119082e0544876813516712406224826f02420f8459980a9031604cc58148f184de04842248b4919f60f82224c449024215b459547fb8c864c2a224c3b50ad204841f081cf02da126489884431fee112416182b926a611ac09485770ff64d1c51447fb8ada0f843fd8b25165e2c3498a89428ff74d241f04449876a05b424c81210ad215ac2b683e1039e18dc22487fb08ee28941bc8a268ff71574898857709d606343fd4449876a05b42b481cf0aba165424c8443024206ac41e846903de03e40508119089220fe099911c907b05ac1da816d0ad2209e0e78499024244c42b5856d07c218dc3fdc47f0aba0b149738577056613ac9fa8ad48aef07a49fb43b582420f841da857704c2098c4658827058622d43fd88c9057202f445e86d926a602a40fa88c30252047c6b148278aee0ed41f0826104c6232c4668827116a22ec2e99397119d209e467863f0ada230424582cb0ac20adc45e85ed03ea22ec2e993e48ff715b4302c37b118115de09083b507c222e413389a70ada267445c43b582420f841378577076a4d342b6860504c24ec2302c12104de15dc1da934d121a04842b68b268aef15dc090826f269a18142b6913c8c0b04841378577269a15b41f082c305724d4c9d88261279d15de161816d02420ae436c83e104de15dc9a981290c0a0f8413082c3017a4d4c2b682b9039e0ba43fd88d911ae237417081f5023a37d23fdc261275206ac08c8133028a199435a9159048a02a46b14605876a0b0c0b6812105721b641f0826f0aee02f49a9856d0c0a24041bc89028c0b0b0c05382b90252181409987fb144e0e1451247fb8232358c62b821901c635d4586861f2809181657c837915ed15de9b581ab02324b5435d86b70cea1b042bb8261125a247c0fa815104ea0a7a2bbcb13121605440518170876b0f841da82610aee15b430293ae8dab16ec9d54605839e05b41f083b504c215dc2b481210c6e16e436a82b70aba) (ReplayFast.packedGroup 6 0x8fc83984490a520b042aa44a182321282506c45d2191272608c85ed088d26f65ec8a590d462d6a4c2c5ed267e1cca450c4e30aa9192631d810b1f5112760678121093a0ad40f48241223e19223e6ca83186e1a8c5bd478b835623c238dc5d10b72460c39991748c9318ec50b8577206d057e0b1815e8aef026450b449d819e01f409080a1016a02bc077857705820ad484781ef143e2b540a68ad9093a12bc01284c1230a05a42e2871b093211a4324878b0f661f6499b882a8f174b443e6878b023e1e923e6caf9103d1926257864911511c6e25784c10b8a107c21083b307fe110c38d87cd15f21ecc415813316391f36137881b026628b238dc85d11520e64450449d819e0484057857715aa2b6407780b500fa287c0f7908f056a0b04050807b0c6e18ec2b086391eea04340b0849d09324bfc22192fd1fee11fc2d78417248e3c6c576871b15fe27243e68a0c8e374adc96889bd0e362c9c4c2471b95f21f3224ec161029a028423e8a6b0e3609bc24e93850a2216147aa471b943a2a541c6871a952b2a545bd4a1da56e4b441c7811905122872535ca6b256e4b441418ed495ab033c0778121016a01f450f81ef211e0b04050807b0c7606a458c84b7095e00940e284c1230a04f42e28b1f082e4b8c5768ad51e3e488c95b92d1164f0a2478f4b1f895e13042e281c5096e04c421092e308160ffc5768443163a1eec3c589870f5d2c7625784c10b8a28b458e81c515f12c763ec889d156a22b258cc0cf01de18ec0d48131024202d403e8a1f03de423c15a82c10aee02bc050807b0c6e158431c8f7502760434085841f09324bfc20e844325fa3fdc23485af248e3c6c57689bd141a2bfe4c28b1f249d28364e4928f14b5272678f85b9141926f64de8af9130926f657c89bd0912272257cc5111bc92bb66f2924f0b0e0c4c5ed4ae18626493a56cc1c5021e3dd256ac79d103f207c426457785b215da559d11318710fa61f4843c8213042409340cf819e42540904aa188ca4aaa54ad337150529fe1a28e2294c7298c2204a7b9d1e29ce9078de68aef0b6c2bb8a7181a60dc2535cc35140a2a2455a8c3a8c9304a42c2864913e327c453846498c9235ac6f34a63887e0eec2404a61848a07ea52ac067025d28b69478a5f14ba289e2dc8a1c943f18ec7cb4a1d94be4ecc52c426f84de27424c2c98513a9285e2998210942b13747dd457b89fe0c0a224c4a70af5033e2248121238e431c07b8493019e1c4c847812f03e127f6160812093f726e413a89c693e34d2c08f89ec93c316ec2dc89ee93b71a8c5ec47cd826a04cc5ac4449824203e42b680af016602d4050856b05820ad411c859501ee471c28d81a3076a1f3424c8ff7207e11243d089db1066206c9a287c893b70714355481f90361f247cc88628893471c3e6849908861654285856d0ac2112420e846913ca268c4d389db13c220dc13a881e93cb1074221856d0ac2240c139899d13c220fc36c928f266e04d45b949e193b62dd431f89e1091217442f287330d6a460c99e8b4e93c32d8c3518a6293b7122c1bc89bd026a27262e8928f14be291451b8a570c7e41da4decbc316b24f6c52a499d8ac24f8c4c2837913ca26f44d78b6713b526164eb89cd13762d9c4d647cd8ada18e420f8421120226744c292690f9a261c9f349a790e60de442f49a38f3e0de43d1487186f221c248dc41f120318e420a8ae105ba40ca41ec119222d09be4ea826f13ad209e0e181bf04811c6e91a8a5a8e2b136c7dd47138c6e18ec92e8fbb0af712a42bd46d982a605445ce46d590d60de442b4577896a3dda097c6370c7604ba280c531066511660a89126889318e436a44058c760fe6047808d03510aa608782a904f50ed6032830685434ccc68c42938a660832124cfe7042a088c7678ec5062e34aa0b6c099035104be81381da82430f84090812f02da0a841da81cf04920a4c16182b90e360fe44d3854305721b6424c8ff708ea1c4c2dd899e87f3098c4da897d138602a40fa815104ea0a7c36186b921e6496c4f8819317250a4e0e78ca907f226ac4cb85d305250fe61f08263136a281c2e985b90c7e151c91e86110c1211942f6897d056e270a149c63f0b720f840e785770932110c7fb928d0e6a1cb430882190446395c29993a684930f84097812102da0a840e7856105260b0c15c86d90492269c4d289711332265c322848502a2174c13a9077261a268c4cf846f1f921c6c2a1845b1e210926161856104c626d44ff897d1386174c13a84850c8e07d40a89077261a27e412489ea8543281413189a885270f84097812102da158414982b70542269c4d589a51332265c32285b90a82121458e42a18596098c4da89ff140e270c2e98275090a191c0fa85ed22c10a4e1f0812f02420a4c131937e852704bc0b689ff140e261c4be424988b611bc7e48eb282db04bc0b692890ada4f420b6c121076a05b415c86d90586073c2b4856d025e0f8431c849926a615dc9f586231d32107417484eb0b2a3cec3d081ef206603dc8c080cf04f63c6c35589bb1396266c4d69307276e16ec4ea416d825e05b44ea856d06f2278a0b6c1cf0ada04bc1f086370ac205b41248293056e0a844f287bb0f7a280c4dc89c7091640cc32385d3154241dc4fe42a18ada44cc31f90a7136627042e9854727d10a4e124856d025e))) (q (q (ReplayFast.packedGroup 6 0x1a8c4a3c1ab02662b5c49849298daa25a449088e5125e25b40d5811904ea17b4320911722a24404201894f082e25622e8c27b0032174248dc5870b0a3d62137c121057e09ba39fc9711356266439f8996922f1ccc94646918d223a7a137c121019e08e41378447025e46bc0f849118356446a46fc5290aa923161bd894690e345b44e6483f8366191c61f87ef12451c2e32480288dff18ec52a904303b51a9e11f85948cd3099458245d181be1922291d1ef1c29044e08983c888bb11ac3124459807e01fa137c0a1019e04840f781e503d611742c5851b0ad215b415f852304de1264221903f1fa23fdc11982b50582116420b8f5f0cd2174435389ad15ee2d5c51d85bb0dfd1a9e3538385135d1a9e51d807119fa341c1a18d008ba3110c05086a70e1625cc4e585d113751c2e2e981b102664a3c52f8a530c7e4fea353c56d09f221c2334c6a713e21acc0998669223a2972359c9f112fe27b450489c5035a09d48a8466980e220fc68e8cfd0686341a22cc41d23de112422c827b002a240a137c121057e15b428582c10cd209bc3598a3716c2261c5ad46b3873628f44d98b7f023201c498c426f82420afc359826f0e16241c1c48bb48e17276c52c46b3857e0e6c1c28a6713be1a8c60046a796be0e145b446698ada19a45d9838917ad19a62b6839b070a2ffa291c121057e142c0508669056a0b04359870b082e1c6c2f1873b0e6619d433586bf0d4e22ec29188d48d4f231445a88bd0d4e233a462cdf90a4618fc4734871a3de111c13d83070d551c6e2dc85bb12a11c2e090866905820ad424c82bf0a16028420e84690892116400a89e48d671c2c466466982420afc33488bf058209e2334c56d1ec917460d68a0a88bb048415f84f90a3a12ac50a81eb03ca07bc28580a1019e04842b0845d0ba20b0411982b504fa1acc334871b12fa26d450389c30e7f174c94681510bda09d439f87328e3721c438d84170252488c9bb86ff8dfe37ea38dc8c514962a2c53b863f0e3523169758119266a255c0a885b9174d21c65188b030d462d2a334c2650c8a19a420b81290feb03b469646698f9a06b433489a113561c6c4cc47cd9442288c51a92bf145519a608c87cd0b721a8c33447cd960e4d1458b46b38daa29e41328a33160a4d1458a45d18142033c090856105820ad43fa85d1082e10bc46588b5117622f446186450d6510be21786451bf2235448b8923122206ac2319301157517463fa85d11196231446788bd0c8a1c6a2e8c42f0c8a174439d86750cd6148c47388df11ae1c6e244871a8a4706ac08c85228d4f09d48b7445d819e048422e82c110e2246c35387cd04ca28bc58086a3168d246e1cd839f14b621d64c38bdc90e321c41cd8b4504ca30d2438cbdb04ca2c8222ec0cf024221c4160845d12ce232448e86a311c1117643a845d0ced21d6217839904f121c64b48965073224f241fca3325222c1240fc5b913911fd638586d48f4319d40bc470b924223949a2892e8db326d413289968dab28144d48265119917462f292830ba22462353c9a513fe09944644677917e274c132899a88bb0e641cd88ca88b347bc22380b9027a1012224c013004202e213cc279127d111e00691ac885f25a4471896b0d46247a201c96512da117447242798cee24f2067c121057e033a139c6d506f60e3442540cf84e6112409080cf04f215b43d0807d0d1e15b449480af1346100a13cc273089215b43d080cf089215b4090844704e6268c24c841d26a601f4347807b120640cc21780f522e209e44ce442f907e240a139c2730db2033c03d81210892111c03e868f0ada3c6c22c82c1082e12642b4856d08fe207c217892888b311242238273082e033c090849900fa1a3c03d856d1e3615a4160908f1d323fdc0f7847f085e24a40e28ae11bc910be31d80ef1fa210a4205842e885318dc31c9252880715b431c87f5206509ce1398449088e1264067841d07e211a49a986d90242110c34784950afa01b40708213143e14ec15a82710d4e1bbc1d093d516c2219c5e58b8f17a610a43858863080640ca139c449088e1264067841d07e24d4c36c812100fa4bf4347807b0ada3c6c31b863b0c72287c7d68f1f056a08fc07a80c306f211642dc827310ee21d448144598b7229b45f98b6b172a06ac1648458907f03bc32490908db30484224868f0ada033c03e807b0c721b6441f885f10ba21c241fc6d9089220fc0674871925240cc8c09090907f048403e868f0ada07bc2ca823f10e224a236cc449088e1264067841d08d20484221856d00da0ad441f81ab0db204648314901a2664f42458c30f23b11a3e28d85510b29111e0908449088e1a3c2b6856105820ad4899897b1366277c8538a031382174c245863f15411a3e2b68a0113aa0e044f14447819e01ec224856d1e3601f40368121145a154c2a882b5047e03d488f926d019a198c4588447137a4f9c4c38a26888f22c4066856d0c6e0e3436a92690d1e45c45318901088e06ac3518a48916315b44c581ab023222c45be8c39156644645d048b1956a22c448d4a4998024d0c6124a2d819e112450fc1ef0b292876187924e920328f45bf878b16ed111e54385b90ba624042f0928d0c4e2d1c5438ba30232111a480c73b0e6619ac35a8147267a046413a8a488d1f04ec480449d80b61a3a224c121093a) (ReplayFast.packedGroup 6 0x1a4a2bdc3030af6287e281863c9433497428e425f8382097a304d32b0c11282e2b2871c93fb12cc1da497b92f63b8477d83dd1c0d27ee25384b10aad019618480650d2527d602782ea93e314d419749e58a56155a4f0c6370b1e146428d8fd293b701642c184c709e60c5c8ef49cd9b4e086c754495789d6255a268c4d909a104260c48108918b14ec46249c98bea373a38ac58b0e29271e2eb9180937b134c8db43c18bea41e209cc13907810bd616882f4935f00fc4d749b981ea18340698f1a935f41ec05f49a193420d3c1ab833d1b6526762bc82db133a14024d2c34d06763b724abcf7312ae364410d8da89347011497e43a5911a225c1d2887e9343268419f83511e4926866dc83391b892676010900c9317018478d42f1808a0bc24c2c38f071a0de45fe498189ca46124bac4ff06ce495239fc73f12e9251619c8d828c672514319902c92f725ec70683d71bfd25ee1ed83d91dcd25d6528837d14b5032e06590da92af3dcc10e8d9089a313442658e8a928f133426984d91e651d4e78083dd1c15135e3a984d709b23b9a32ac05b0372022c32a4109808e0fb40844945a05a0f541ee8ede925f00448fe49299a72343410e8d20924324a44908d30925324841868d3292430c5418d8eda923b247418c831f1a61247669b831b1dc524668e390c701ee124c1da4915871a0e3c44e49078ae23f34538490386f62ec2385ce21063634122d6c1c50e15044e2d6811291b700e467e4079806201e2462c4d11fc123067328ea9043a3bf241fc4eb07c11fee19e834f1db91f36751821d1cb51d1e72e821d1d4918363068ee3061a3ba239fc38f06f229a2392c4212726107a37fc11b03562862364c013004202fa359cf6317a9062e099818a8c671d1c702460d86260c6476d43b788420edc20f4605a7ba183224ec4f709391746357828e8aef18ec29982110aee02540d44455858e174c13a86330d7a1b24151d25b032e0a8a217c5b708aa3eca137c121057e09ba088d00702221c941af835b1e49100e1de841c84f30dec3b9426f93fa181413c8403085e15b413780cf02420ad42e886ff0e7e0b2c06387fb0a76162c11d883f0d661f344608975070a25ca460c63f0932110c09082b50ada06b42dc88c501d6268c08f9085120626fa3fdc42f0806048415a80cf04de1bfc090826f104e033c217856d056a174431d84990b2a3fd40f582410aee285c04a8017003e008c0d48d57081604f23e6c6b3130226e44e381ad13f6054489389f5082e04a42e389ef13c24b5a359c97f136e27140d686b304ea054420b912713e51cfe39f89a88dff154437f460584f210bc2b680cf0242158445a88b9119a233c46082cb091622ec15a87cd117909e62178121056a09e430287fb11b615b42b0890706fe28e2483c63f0592174c48c8a47070a291246dc7fb0c0a048415a8279149e290c2e9813304ea0a5c35d866b216e297a3fdc60504f2048415a8a33151a2904526813304ea17b499f8665148242dc52e4605885e15b4090840304f209bc30287fb023216e4462c499207e3fd49b9483f8026070400d881f80fe07c23fdc2b506fe1fea2e8c27b003e17423fdcb6b0daa2e52302c42f0ada048415a82790c0a04640d887fb02662d7c03880a508ca43723fdc1b1028a199c052846520f9181608c8c07170a2b945d44279885e048415a856d019e158413c88e511a6239c46d88d511ae0b2c5854279885e048415a80cf0ada18143fd881f06f209e240fc6a312291bfe2b581cd0a3609042bb8a170dfe49cc0f847fb928e248a302c1ab121a25b44a28921125e0b2c065848b0266054413a819f0d8e45ba201c42f0ada048420186051402277c4d2848b05960ad4501897b0ac227044d987cd8bda18fc2e982750e421b048b74605880610bc2b686050f9a0dfc53347cd885e181420187cd0ada1fec1bf86a316c91fee542856d17fe122c08c812116fa04cc07182b517411f36090856d150e3004245811916fe04cc07182b5174518162018121019e259448e82b5103d100e2018395085e15b4067860488070e54217856d019e100c3e6898727491f362b688c48807033c472896d080604643fd442f82420afc21746d9826a3e9c8a4466988c641d2217c26f019e04842b082b5058210bc33487cd0db20b242e9890712fa270c50382750bda18fc41f490784ca1cfa3e6c1b10f9a241c51f8b83023218fc2dc898723922dec5b884170252171ca018b6c920f06c4322826514422bd4583811902a216e48e48afd130e2c0420b8afb08c64c047f747cd8ac20b242e987cd120e2a2c525863f123309d42f6933d0d6e1ae4360871f03320a8a483c1b102321b545d3863f1f32241c2dc8b97173e472420b8b988dab046409986d48f9b04cc2e981b10ac219141328919146a4fec48387cd1452105c517491984ca1a8c0998b1702321b5613a815101c64cf43178d550d6d19a636a89190cd22e0248cc91904ca29e248cc133162a28cc5a68275023245bc07186c30c624f0a217c561125210bc46588bb116a22f446786450592174c13a85ed107f45bc36186c10d721c840ce925a885f15844948957123e23544918645035620fc08c85b9123a472448c8417085d255e2b08956925714fc8be481f92ce24ac470881f1211255e09989290ba6255c46988e711ae4a3413a898492af)) (q (ReplayFast.packedGroup 6 0x31a426f84e506ae33721ebc07909da137c64684e519ba0eac1448c7b06a6335c1fe909c80f312a41d5848b090a1b4c1eb80790e4e32d41ab833d18be32b48d48caf16721bd43748b191966138464186ed164e0e8258cc3ab07ae01e43938cb506ae317c254833d195a46a465780931672063437a86e90da6122c242850b0b0213bc1d0804923a51c9e36984db1966139c6418727160b317c64e8af9891612142c3921f01d62c12393c623047e156c57c8c9c8e1f03b464e46f196b20e82377d21f1939145e0c683a901720f5428b46ed81c2024c0c68b3b017101e61eb80791966136c65a866186a632c228bc04718e501e61eb8cb107560d4c1aa8cb509ce320c03c8c9c898b011c58c446785120a14639922b194d01e662f86d3098a122c2438199033a12142c386ef0a2e47746558b45189203b41d086f10dda198438780790b7616e499a84668ddf161c369848b090a1c8c393864d0dde0bdc1d08cab01da2d146244b598b0e32725aaccab09e60bdc326872323b632721ebc3ab07ae2d545ac4b69869e33625accb59069e0d3466c4b598da612ac25484c509ce0d441a683391916331c633803d1fa22d3c66786cd0e320a2463c46cd807a32f489c82f71ef61b8c64c86890d9a327a5aac35116b20f5c1d586d3095e12b425484c509062da45b683d1169e0ea4015803300761bd436d82f7069e0ce45b884e718fa33046298ccb16aa2dba5b8c4af095a12a42418c4118e23214643806116df024c7e8802902062d025b6cb5916d212a45b684e7191246a419c8c8696db110c254834f06722d425b4cc5b09ce0d3c6364b5987ae142c1d586d3095613140e3803d09de2d3c1a8833916d20a2411f8b5896d7011c8f7812696d30ce4262803d169e12a4311855b16d62db405e818905122da25b6c4c5007a2d3c25584a918ca318c931842b003e0f941e44b6b8afa131401e848b090a03841d086e90dde1b4439382e70b76145a5accc6516b2315a5b4cc75235231da5accb5918c52d9e1ee83e516c90f5e1d586d307ad2d962438bb887db0fb48144b6387a20ea25acc3ed23f52d5e1448c7c96ab122c244805500c20be46604b4f87a22d5a1ebcb4f07ae0f441a7835106722d525a7c4c506a20d341a78339169e2d545abc2e71f8a0ea25aac4a916a2136c6348cd7199246a46684b5199b231b466591a919a50ea624384890b320ea25a7c03d169e136c2708c8e969f00f464684e716970d3c66e46d38952129c3698b4b06360c641868c51197e49549718061169e0d441a6833918d2335c664849308663f325a7c45906a231a25a5c6d319660c4c18f8cab189201845a78b4b00fd2d3e3698cb3062632ac18f8c49168a317c25391a5080e32bc2cc925500c24b8c0698b4f193a2d4437e8689243e320c1ab84e719692d46243848907620ea407d80ff079a450c6394b4f895e12b424181a921722d2e020804318e62d1e1448c82968b129c8d2925500c212bc2568b4508b2034c0568fd6968b00fc253925500c24b8c25784ad0952120c5a28cb1235e124c1fc802902c20cec7e68cac968b00fc25391a5080e32bc92a806125c612bc25684a9090e120c2428b41235e034c2498693193a0fe42b68587005204140b08c7318560f5420b8c0e9683485c7e646d389b61b4c65a835706a6317c658818d09c22cfe6418b3d851240fc6394b3b808e2c2a59cc599090e12241d883a901f603fc1e68f5d18e52cbe0838b2d850a329a595c09300512c9e2c28c9c96170a2463946d389b60c6c18684af095a12a42538351069e0ce46368cc118a6332c7e88369007e01849718fcd012643ac01443ab87562c9c65b43ab8756120c18d8319061a0d441a6834f0672315466f8cc318de336c6708ccd09fa49fc1b391a523621034218863c87572c2c640848709122c9c65b803b06a20d341a7833918de336c6708ccd0a5a46a466a80ff07a60eac32986d305ce13648ca8c90964f2c9c2728ce106ae0d4c63792b519b52c9e174905907de31bc1aa8cda963f0234049869285ef122c24482f6963b0f347e74b0b961632dc4fa8b0b07ee32da58cc18720cd2c2e1a8834d069e0ce46378cdb19c233340238189047e419a582c3a10dd61a12580c4d903912bfe02884ed0abd2bf62a69092948341b47f58a411f723de40609259135e14bc2ae40ab813a02aa283c06b0a0d2be60e78f7895db4b6411082151b352b9600891f695b33d840ed4ad7897612b42ae4a8d951a0a241428e0e95ab3ae475e83171a452aee053938095672acc6c693f08a0f141c1834ab39a2e34441878d1295432b2c2dc8ac8952b0abc6354a8d9bb60a1c7354a4d8ade3e845268258950b42bc13e4a7982a20a9486f917a94ef4fbc2de85b9177d220e44188850b7622ca441c5bd0b72220a536c1e51f410d0671b8e23068238c2535c233017916962d485a50c7929a62eb863d0b521052531c23f251529562728f7e949f371c6e683411b75293606a820e876b407c27e83b500d63e82521ca431f7129262348330948715bc5218592948f167c2ce863c948715bc26d849903ca480412c4a41a0da433c7f54a3d89b6147251dc23320d928e60d38374945b06c4870448f81a6123c07a4a2ba58a391a247d08301a61d642b686930b22164c8d884fd234e123a2f9c5f30c7a17d47e64a278ada034c7bc859123e6) (q (ReplayFast.packedGroup 6 0xbe6218826d08420fbc0038cb302260b6c00282f8861728e496042f98ada120c242925d0c7a175c20684c30eb21dea136c4310856044c00380050756120c20b82e9196632bc50c925d07521bf432c826d19660b6c241862b1f5a32742eb840d098640ac4108cab11021e9464b8a611f3d09b665a835718be3e8c7e84113800e0014258852d0a62044c215832b04da0d3c1858321082e0be2190c34f091612145f283ef07e611c463989010232299a185c4b104da0d3c0038005079a12c417cc2e923ae32ca136c007000a0eac245848919ba334c8af8cb509aa0f441d486f50db609b45a7800100660be46299255198109b6186831b198249fc62941138a6214b40898005000e337425891d6822712c40028113037a0ba413642ef97f216dc5fd426d8afa001c002851d001106f62438485082e0e3c5e64113822614c429684b1000a475a089c5310a5a14d400380050756121c2418113082e163431e8c0f0812334417483d11965044e298852d090e12142c68c2a80130d3c65940078756120c28580070b020d3c08981bd00120cf41ab8cad18be024c1778caf04da0c2c20683210a6a14c431e43a187222572190c40f09062d047e8430b995a024c1778caf0a761224242830b1fa23f341b3832108d21654610432189121214190858d18410c86244846d16d6163463983d518150c2e2458489090a12c4298832106560c2c5f7846d088d0c8624384890b1a306a177c40707ca10ac93184b9078509b61a78581031a0384245848516721bf437a86a90dd20e8418f8c4920d232741098b3d1906077c118826d1926091464b4009801206f60038005037a001c1a786608227001c1a7811305de198217bc21315fd0bbe0898007000a06f61a983571efe012c6334113800e0d3c002811306260c7c6558c4b07de0bba089c3ab000e0d3c002811319560fbc1ab83208227001c2c0833d07560d3c26480050916121416884f305ee1b7c36e864d0db6194c37587230742144c1ab80e1022606f41f78320837b32bc6568c5f0126145a089c4c907ca0c846568c5f085646a40898b650a3e329c2d981bd09490c8682e8f5f23320f1a176c04b012602e2003c00706420bb21f6c52d09850f1e62b83c58512316a190c00507560c847bf804f00a241fc1f78c7906530a246454321800a3dfc028804f00960eac190835518ad0c86144835518b50bb6003800507563dfc176805118fa0a246474009800a457a003c00706a20024003832907561324285832107a22d3c01d8c7d194a16541a6858719b20fcc5de432186420ce46654321869a0c846698cd916a210ac25c83ed16ce31f2194c3ab06520d441a6823f06720f1c29684c90916121463383c518ca0f445a783a9005600cc37a8c3d0db61ba462e82f70b0e31841d0806101c201fa1e2c42b24c6007c04b809b09060f941e2840b03510f1e11f835118c50ca61d5800506a20d3419c83fd078e331c8f68329091612143118a630ab603842be83a08653132437386e90c9a1bcc36882f708ce0ea4173803b0651119e1ee83d106510f1e264848305b614b48d88fd10ab215742b683c7002600ac0248047169e17cc08384672352169464584c30a061b32233c489090a333c63b846b08de0f7460443fd98c6319c1ebc52d23d90f1e83380931fa2123c05d4329897214b46628cb90e3231d2045c48b090e022c293832881f715b41b94007996a002400380fb232a317a083c5590aba15b42fa863d0bae316207dc005090e121411d80fb020e2f3419f80a906aa32b452c8cb10a5a11cc2ae4107820e14b419f8cac820f03ec2ae907b090e02a41aa8a5708d632c207dc487090a2b0c562833f06aa32b4658852d08d61572003c0090756120c64180fb1892001c812828504260a246538c73038a041c5828047030e3cec7cb91710179001e64180310756132434086870d06193432f865105ee32ac0038caf080e1a5c64984f500ae14541cb8074800f1a1c32f86810de6121c24485990762001c387807481f7320c00483ab01f632bc58583eb078e2d5207dc3ab090e12242cc828918e603ec65582f70dbe194c1d483b1079a0ff207dc061075616642438489008201fc23383b101f60f5a233c0e10916121437a86e90de10f5e020806100fe0b640808ca7038a00a48b88125015a03d203cc4b10ab1002600283ab06320c4c18f8009195631241eb81e919060f1c6578079079e0f546588c7300822cbc93043c7880e0f1c59643fd81f6497a1ebc319000a0c7c0048c4907560f5c65783eb18e60eac0f48b4687af0f3403c81e9190501e61d486fd0d121bbc2338c5e80133dfc82c918505d230f400486ec800b0eac03c84df09da13941eb800519ba323c18f8c53218a0fdc5ab400587fa137c25584e119a200141a992fd19ad13861f382eb218a00446289023062a101c65f43fd863e0c4c25384e107fa1b4c1f3835718c91bb61f38c4c8da70bac862800d189646ac62643fd89da00141fe82ea89c313b4025909d07fb0ff497e835305120fdc63c43fda5fa0d4c64543d780f20eac1eb84df09ca0ff436985950b021382369c3fd09ca137c65285950b0e13862448485178e2f5420b909c87fb139427683fd191e0d5c62d43fd87fa1384175804f0512315a270c4e518da0d4c1f78c6687fb139457c835719490f5e03c84df07ae) (ReplayFast.packedGroup 6 0x32ca004c11300a200142458489093203ec235846905d20b845f0851300120dca170c3cf075616dc17043cf891612245f88bc900120e441b9895885c30eac245848917962fcc1c8800906e6151207dc48709122f0c244848709162fb41c78391183603ec4a941138226105c00282e905c241ec0288007075604246598cad079e1c5419e8cb482130d341e8835106720f746638c6318ea042466243cf80a2001c00283ab090632cc656833d067e0cec65a8c5f1962185c214925d0c7a28643648f3b0bae40f2177c36f0d26101c17f81a306521102170c3cf000a105c174811300a2001c1d5848b090e0b846598cad067a0cfc19d8cb518be32c438a843708fe062463983d5195e101c1b782ee886f105c174848321b210a42ae91ff0bf631cc31e83d5081232ba214c23d167d0f3e1d5841714ed0f16206863c860310a41b74113882e0144002848b090e120c24c811317562ee4426884f08d60ba4004836f081a0bfc1e24113882e1264245805102260c0400282e9090e0e3c1c883cf0ada00242358c0e879f105c243848306de0dcc16c840d05fe252c3ba83c58c7a0ca62fb85fb09850c061d5848b090e2f8c23585b917d500260038005090618dc2b688df1432002466e411397d20e3c1c88c1501f6253a083c56d0d25014608984990226001c0288cd7020e0d34659410780a2001c00286590226001c028835519ad01462d98113000a0eac2418301069a0d4c1aa805120aa32d429691b10ca6024c33191b10a5a0b6c2418485195e0f3c08383ff047e1312028cc5f20ae3dfc62b805107890c06089800507560c0482b8f7f18f201441944301822616cc00283ab090632c426a834f06a23364633852d23623f4432f9195191600f45a7830d063632f4627840d081e0c0417f84590a3a124c21b8fac8cbf46c429681130b6600142418ccf0ca7102421a8fad047e1562083c87b020d17ce64c8c95048a327a2d9c5f3083216cc2438485091217cc60c832b1112044c16d8007000a2f142bd839112aa194c26184fd19ae0d341aa8cb30cb34164634465389663f2c8d290c68be7044c24c45b382261224242848b09322fba185ccbf061a32ca136c0d306e9044e089848b090e1224136857b06162fb45e1838f0722306c3ac89528af7122c244848517de2f141c7839118421d644aa430b82260eac245848908d211ac1858be117e616dc5f8430b822609b42158469000a0ba418583ab08d615ec2b68fba8af712241ba80d30a2615141c88bcb0b6e2f222a2c95b0b6e2562289cbb707222522185c007075612246688cbf19660f441868bb684db0c2c1364433871e3082185c4330862044c241830b06d20d9c19792e303510cbe2418a1e8617120c2bd426d8226122c243848917da2f0c1b3838f0722306c4a9826d0a5a1642136c489090e122c5f683691f9a03d2089c007000a120c089826d0616144c1978335001e025c7bf8cb30a8a0cb41ba4545890618dc2b68a188a7b2f3428bc38f1855144e13681130a050c2e13681130616140e04d833487fb18c40ca819d0c563eaa1e3c63906ce1052185c30b0816044c24181a9012e498a185c26d02260eac243848306160fcc7e6832f0a260f441a88bb9061a3184196c40f24050c2e1d5826d02260c2a190c48b090e12145fa841717c50c2e7e68335012e144c1a884d50906315c01d81a9169e103c1868c6084db044c00383ab090610ac218843304da13541fe832d0616105c235846d0642334429e800719a20b6c00284830a060f1c09d81a906d20dac20a8a6918b10f1e1d584d5000e00ac0208b4f07530c6c628432185b6001424183a90a060be41908a1887530eac26a82db000a120c1a7835107520f1c1ee803b05ce0e4450c856d0c7a104417c84930ee90f1e241851714310ea636786f307522d8c63b43a98d9e1bcc1ee83a919a631942ae823d05123222185c3fd000a044c136843105b610841f9847108de0c2c2a283c70a2f120c1a7835118fa315c7d6840d05f21d6422443c785b6044c13683ab07fa10842378517061611c426a843100762d3c1a8830d06360f1c3ac8c61235e312a1e3c40d078d15161d584210a2e0fcc1fe8007022609b426a84830a7b31ec01d8b4f06a20c346348cbf081e2d02185c007000a12142aa84a5169614747dd82f90615145e1fe826d086210ac08982db000e001466885170a7a14747dd830b89fa0c2a29ec2db078e145e242840d05f232ec18688548a270d446324107847e041a270cc11071e2eea1fec3ab000a001c089826d086210ac16d848b090612141998fd100420d3c1a88c6d18d2319417c83d11f5a1554237846b17c909b6218842b02260b6c00380050756120c13683cd22be32cc65783d518e60ff42368a1909c20ccc2b6863d05f2140e0098025024d13860078942894b245442a446789fa14721fec26d05ab0f34210426d8862044c16d8007000a122c241848504da10841f78cb305aa3f444348baf18be0be44c283571f5a32d216ac26d084211bc1f78113000a121416a8bd907fa2f542aa853f19690ff600282db0226001c218826d08420fbc659848505aa215417c83c789060c862b6863c85f313ec2eb84c285ab0eac215826d08420fbc65783a90df6166416a8007196611bc0898005090a0e441c782f90a3a226c2aa8c3709e232d42a2853d0cf9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf021b6c32f09060ecc21e81a1078e0dc2197c3cf00a200142438489090a3064445888918120e841b68c250b7e17d42e0924721d20cac26183a3065e0dd21d1c48509120f3c0288c09000a0db4612848718320e842fa81a307d10db61e7848509120db41d18c2086db0014301856d02260db42e243a1800a0f3c0288485091230242438c1908de11c41d0856d022629d461283fb088622242d8862f03320654315860b0e9a19d48bd817712aa0d441ab833f0eb21d5465a8cad09fa0fb21d0c3cf091212141d043cf893200141f8849927d600121e2c7490e6e41821d0c3a118410e8e244848507430e3c5e241138906291a028c05101170f3420e4051890e022c06983c500a20e845e84051890a121c1e28051179a0f14045805102250db627184dd0b19044e243848505c101461e680052346044c045849908860f1406d80d3034e00142d886310c56014428585dd0e761c041b683a907460c340f78c4a874713742d8848307be31241d1807f082a042400986350b3a17641f68fa314310ea618d831519550db63188487032a067431593fb139d014604583c50eaa0142089c08b09320f1406983cd000a121c241836d081a291c31e91c30c26170c26e858d02250b5616a83a919650f161e68005078a126423585c6878b022c1e2836908120f140458369079e0dbc19582db0bb218d42418005148e034c0d183cd087a470c0028485234610cc26184dd0616163449c839717a90f3e31a8413079d0da606981a7090618f421a82d905fe0da4242843308520ca221ac415086a0dba1e2c6390116069c1b68415000a168416e836b01a6068c1e683c5139210a42e143c58ada12142149247113a0e5c3bd42d586320c7c624408b81160b521b8c3c506e903ee1b880fa82930dc40a4408b879a001404585c68837118c86b866881171c240454371869a0d4c65a4149890618f421880fb96d232c2079c5c70009022e19683cd000a022c079869306e215c42b682d9029203ec2748f830026130a07dc48701f610a41c78895098503ee24380fa829315b424384850a7903ee5e78149139d03ce00283cd01160cb48d185b10c62121c0ca819d0c560b5407d885117a2273c1f680f306ce4e7c0a4811b179e295c2c6907b076313742e14149890e2f441e680050b6218c43178195033a18ac9cf85e102361cd452b872d20f612642e18bd30886137421b860681e7121c00283cd234603ec4e78bd10b6218c40ca819d0c560dd42b8856d0bc21cec33581491f9a044c03680f2865b15d417f837481f703ec002856d06ce2854185c30b06320c4c65540fb86ea1034241863d0a6a140c196408b811618ac0ce8195090e18c400280fb09060ec452384870ada0e3c61843b18c5606740ca84870c62001407d85b109060ec4523856d273e0e3c4fc43c1878e291a1d8c62b033a0654243863101f612e408e8fcd20e60f02045c631090e06540ce862b1f261a4c2b6808b01f7273c9fd8bd081170f34045841b09560ba2045c3cd000a12ac7dd80fb063e0c64045851681f712ac17480fa811700142d085a30b2e0c641d88cad194e09bc045833f18bd0ec625591928117121c2448513241232b46578c9702020ec4372808a8a2f32d48c38c528a273dec65244c5871e3e8c61543ed85b6138c1f64437869e16046594429800a138c274841b19960ce465a441b867a0d3c65643fd82c200a21e7c1a306d211021e0c391118d0e861c8896082270e840898bce87430e441c7895e80a3122c2438051071e2eb40698113872e24da028c48b090e2fdc5e780d30722257a004d18501f1001602880090916121c242800517ea2f34089869305c3034c1d04113890a0014004848709162fd45e6856d0a2d04261b783710c72001e0d38414800b04240288009000e044c2b682dd000a1214170857b094a0f3a170c009000e0b841e684070835044e24484850d260dbc069840712aa0e445e24007822604240048051000a12141e0830105b2001c34982ef034622942fa8440800f001c08443c1891212146128bc50bea11040d1838f0d2615b4610411382260b821dec36f06e218dc86943ab887210ec31b90e682130eac242848b00120b8408485bd1801049e0b39096821300241708051000a0eac1e085f507fa0ef4220915f02c212142458a67079a277c084811b195a31cc19f8127008e317a1dec48b090a002400285f509122fbc20483bd09161214435886909062ebc4c290330c790ff62fa8a8108710b86004805109161224242842907fa0b845f78be518020ecc2378fe885c30b84002805100120ff4214848508422a04003869306de068c16c843b05de11bc452400787fa0024540842100a2001c00284830c6e15b421c8a1907de03ea1fec00900a2001c002848b090e120c2428bf51f262f344fb8c2d07fa1a4c31b856d04de2864650442980120eac2438485085216e461643fd890a121c2458bf501a6257403883fc885300241d5848b090a10a42dc8bfe88530014028800905c21214214869306de034c16c82ef086721541c8877a8853001402882e10c06001c24186370ada10a41d98a19087233241f78cb311be0d0c66e44298ada002424284e0879f0ef492342e189121214004805109162fbc5e282e10d26034c1c8895485c31224242848b17de15b421941138b7a0eaa07dccc90672) (ReplayFast.packedGroup 6 0x116c6d68299a16a2a12126c2c10291066e20485da82930524500838d13a905260cd8a09148605220cdc19b119a28241268a4314090936320826713260ad415f89c512fe26dc13a916f0d861afc35c874321e645f44f98463082e27b20cdc22b01a2066c12e422d879a04a44bd422b8ade28142bc836d13c508a62558554829314fc502413793da04dc461822913de08ac4f58149072a27a20a4c13711860f1c4bb8149131a028c5218499133e3fdc13080bd0b7236aa115c137072e230a114c137118608a41cb89ea845304dc461822913b23e8c1ca935913d108a609b837f118505261e3897705820ad44f789bf0b7205442f6863f078e25dc09b88c3035a08a40528148826f04dc4c682c107be27ba0b7c2871cd104de0b7813703e649ec0cdc1e3018105be09b899f03ea26fc4f682b913de171c2dc819b0786151c15c89ef0452171c4f685b91df6084c513863f026e0f1c4bb86110e961a6c0b783c702523834109821b050636ac76c892f1f8611fc13f812709723f420cdc9ef042627ac2a082630ab63c020c9c641125505be0548547045904de1e389770f4a1e9c4d8813713de0b044c6816f13d604a415c89bf02a209d414f86c30d8a1ae434f90f313ce12440c98297052a066c09881d32072267c0b689ed0456093431e85d90bae40f42c7850b03d609f413a8ea11d6a088c515828c849b1584090824c845718644f041939362174c4f6416f93da05bc28889ca82df04dc4f789ed136205bc4df8275078e25dc0a882c1131a0a7c36186b924b6064c362869b0d8e19d439b86450ba6177c054854304560a240b8416f826e0ae44f74137879e27ac09b898d02de08a432082b5125626fa0b7c3c712ee1d0c35f82a5056a26fa09bc229079e27ac32089b1078e25dc3d287a7042615040b78263133e03444f681210ba606542dc825d137e074c98086110e921ae414c8193032e04dc0bb815f0e9d08a61e3846512ed05be4d883cf13d60f1c30189ed02de04a42e385b9032a383475689bf05060a9c76c416f93da15041e3897704521a6434d86af0e96150430185b90522171c8a78f011cd205bc8ca8daa879f180c07083c707be0f3c162812913da171c2dc8e0d1d5a0a9c76c82831cd207a40ee81eb15fe34ec74a8eff1dce015c265831d1fbd0f7e4d882b5137e06544f643cfa1460f0e1e3897704de27b42dc83c3093216442c984430a76142c95943c393da261c4f44137826204dc1e181a8878f27b416189ef1362065415b89be878712444f3416d841202540b64301885a0f0a067c49908ee431415f90a120f612340c2818d1fee0c047be81ef1342156c2c980cf13720f0653b83bc87530ea46e9834f1b750ef677383511b550ed616b830b13410ece1aa83531b710eae19f83511ced0ea61a883571e6d0e8e296833487434cec0d44383897a12bc2ae4371896e12bc28e436d870627520ddc34f03750dae190882686d3071c5468f0705063892197c5430a8e305a195d14715de151c61d4321897a12bc2aa430b897612b42aa4303819a0cc2180d073217a0cc217fc4b10952147212fc1c304bd075690281d485df007c007812483770d441a68dca810b06ec042864a85c30e4c56742a3808e47520dec0ff07aa16641d74199833238641e88e1283330f741e98f0e82c3058408a419584ea174c2f689170d6a1afc151411384ea45bc08f85d10d8503ce819859280a306bc8374005891218ac0ca8199090e122c31780050b62014408980f317da0c844ee81bd14ca126420d862117f506f624580f300a2121c089848917da105c0de800485ab13f418141bda0f6171a079c0f30932044a079c11308d611a4079416582ca0ff20cec03f1655044e0de811309121214245805117de00142d88631032a06743158baf05c2101c21083f113be2ffc17782d500da3afa177c48b090e12145fa91730a0e2ebc435886924fe13f4194851d087a10e486383b512822ca48dc8071188a310c1228c4685c30b841fa8004837b1214028848b175e00142d88631032a067431589df17fe06f421042e1a34600120a4d0e30c15044e00284dd09d2129c028848b090a2ebc185925505a903ee003837480a3001407d83f1000a05241e78051090a044c2b684e0829303ec19783cf00a20014242814905c20fc443d82ff248e0bbc19584c30bb20da419642ff890a0f3c028800501f60fc427184dd0eae1382170c2dd05b60b64180414981f60f3c0288005090e12141f88c0c81f70cbc1e78005090e120c24280fb1122052417082ff06ce2f3452383ed09890b862438051090a0f3c07d8c0d000a16c43188195033a18ac6168bcd13ee06f61fa83a91d7d05261e780fb05c2121c0288485181a0cbc00284830292167431e856d037a30aa0a4c3cf01f610a424284871122224c923848501f60f3c243814885c30f3c242848701f618dc0a4c69305c22f3207dc32f01f60eac20383bc81f70cbc1e780fb03460dac1b48635081210f207dc32b065e0f3c0028485065a03ec31a86370b3e17d41b680130386070425784a5086622947bf906d029220342ae90130faa11942f9436d85b6001426183ed09d2052207dc483000a0cbc1b8832d06560b6c1d0836d098613a407d436d879e0144242836c8743120c002832f06e20cb41e78051090a0fb41b6c36d10f50dc62d0843d0342)) (q (ReplayFast.packedGroup 6 0x1c1c33582f3145a202453887668c5f02dc4c382bf0f8518ae05b88128b470b6416d819714e2168c1da45bf8ba61e62229c4bf095a171401384bb05ae12d400a82dd0b7e04941ff862b0f221fcc3df898703560464382845308d21fc2315c4ad002a16fc2af8023097602dc10684ad002a157405f89568b7f12b400a855f004612ec05b820d097e171425a82b70b7e2b5c4ab87f30fd206543f245bf85ae0b740c685be8c2f0e040cb88768b3f11c42cf46138912121c44346078a22390a302c197281e1f3c1bc87ca82ef0b6c16e81768bf73cec4d045f7892a107a2f9c1331061177e2e988308bbb1f743e187d30fb6173c16585eb1415173e2e987c48b830dbc3d145a38046005423b80b88a974894162447981a60dda13cc54b048106960d2863c800f001c1bb419785b20b6c2d040b7816e09e42e0819686cb15bc5204197802a009c09284bf08f20ad414085a3095a0b5c16c82dd0b8a065c43987dd116621143dc82c702a206ac08c882f04ea446c0998e1108860ffc24584bf095a171416d88831c660d9486d4197802a009c0928479056a065c2e78883097e12b42e282b50bba12fc01382b50502177c2fd87bc8bbf05440d581191c3209d441188310bda18fc2d9419788f20ad40cb87bd0bf61e6a0cbc4bf095a171400a8027024a0b5c16e83ff088611e415a81971f8201b42e781190bba051c0a886670ce22d4a2e7c7c70b971f7c0ca87c4832f0054013812505ae0b741ff844308f20ad42d180a1147608cc8388639032e1f3c1be87da832f0b6416e81ab02324a3c0988197026a105441d888f111a17b431f853f0c0911e606885cb08f209722e5cf3b0b963f0406880150c760b147cb82a7095a157c25f82d705b207bc2e283fd249e37942e7830f0f95173e16b82d907fa493c6f2830f103a217c43386a30f3d172e79d80d104ae078c7e045c184f202dc15c80230582034484d847983c63cec7e04279816e12fc256802309760b5c16e82c304f2167c15f82b7041e171483690710b8204841ff88830bed09e60688023057e45ac0f1818d1f8102de2e780b70b9609e415f84ad002a008c25d8559017611e21dac2db076909e613c85cb0fb6168c1c587ce8b9709e42d18a430b961f3c1c487d68b9712b425d82c3057e0adc2f94175857e1f7205bc5cf04f2110c0d685cb016e0ad42ef86071062206408c81510bda05d433a874d202a20ba303c5df04f204cc0d684430232421c05281788bbf02dc3cc82b50f7a1e6c0ca87b8816f09e40d680b70ffe05ac25f84ad097612d416d82dd058a1e3c3f9812711e21fc205bc0b7148609e42d185df07120e6c42545df90d60e1442b41778f5a049c3cd40c985b60b7441a812710a502de13c80a302d6008c00a80b70886168c25684bb0aae032413385431b510326051816b05b60b74437882d0192225c09382c481930b24064848b035a054c0bb866f0cae04cc3da45cb8b9e0b040b58023002a02dc16b82db0a83188c4d0447985ae0b6c4d0427984f21df452185a30ee612b401184bb002a177c3b285410ec211e415b818d0aba172a2a0c765095a008c25d801502d602dc2a087890572188c2e5c20f0abe255a2a0c01502d61d943c084bf004e12b425d86030a82181c2ab8777025a172c08f93c88bbf09e43be8a430f02168c3b982bf056a0b043b0876d0f1205442ef86410c0e1ddc2d981ab0eb9181e23486cb0ef109e62d182788bbf17b416087888b9f177c2e745fb832a1e622e0c4ad09760b5c16d82bf0b8117ce2ae85f28b83061c2e045df857e0b0c2ef45f785ae0b6c16e897b1de63bec77b842510f117ce82081e51499177e25680230976005405d855d0b39173e01180150172173a2eec8190f36211435188468ba30b042ac45cf85ae0b6c08885cf095a12ec2ac855d057229340f290508b9f0b042ce8235061615bc3a081e50b2517062ab81108b7f061c1ff45b3823e16f47c7446d88da167a2d1c57905b20b6c06e83768b4315b41b7459f82ba43da2cec2d705b604422c6c5b915d915ee87a8f1b04b915d630b863c8a17138c285405182a2116c05480508a970ad4108454784ea06ac232883c8a8b14dc15782108a7b15b44c543fd951a0ff228bc5290a5618f2289c4a723950b9e26c82e68a174034261852f04b513869bb811f12f9134625491be898b2a5431e4491928e134473d84c71cf10b9e01e86d705cd12360ca8b9e890743d47ca442d8a5e10b2231c235226910de06980cd066510d60908592886715bc13744318c72164a216c3a70416025412e442981a2097220dd1e105d5041e069810688273b641418e0c87fb0da473e43fb9e0236ac10f8eac87db17f415943e9957623ba1efd2110dc248721e7c53508620cd21e3c4b3095614721e1c4df22bd0db63269210852b10ac1e4424d8266473499e422b801e00fc021908082930934502814906da08ac068825b03e609740e98149136e0b0c16082b9052a25fc0f189c502a209d47e0829f24b21b0c54a86b90c7a45b424889f286db2334133836c852b08ac068825b03e609740a482c3057225fc4e2815105290db61608992854b1244858424d849a052415282b920da40e406881e303ca03c4820854b24850a560e985cf136e09d414f916505290a960a482c31486280412682b91f7226dc4e28275201225fc1158623017a) (ReplayFast.packedGroup 6 0xcf401185b70201009e1e981891c65008e44c832310ed005600380cb05b60b740138843024e005444f8023074a0b6416d82dd02120dec437402384e60074013800710860b7416d8127112e112c00a85bb01960b5c0118f291e423cb423d861d067a3caa011c273003a16ec06584bf095a172416d82dd06723d1a00ac01505ba0b6c00380271086049c00e8273019612fc25682d700460e9483d85c3115e0c2c2db8f53069e3cb2011c027004602dc4374023804e008a00ac027002a21bc011c37910b5005601382dd05b6001c4218127019605dc3ed802305ae005416d82dd01721e0405280b7074a36d419c8dc0816f0b6416d82dd0211009e05b84ad097605e40ba855505ae007416e86330196009c00a82c3025905e606584bf095a17220bac01d04e616ec16b82db1de63c041a18ee6816f007413980cb097e12b416b82db02ea02dc2e1830b0bbe16dc29f8f4d06723cda0bac0b7076a00740038273004600540ba8847056e0ad405f41758a7e0f146cc40b7800e05d405b880504c60b043f44175895a12ec16b82db05760af42ac85fa803b032c00e8885000e0ae441c401d8196001c41c801d056e1f4200ec1750196001c41c860305ba0b6c093801c82eb032c00388390c060b7416d812708f612fc25680cb0c06170c16e82db000e20e40938879089e220c0ba401d82d611fc24c4007800e00740658273032a208a080c1011e6d05d625684bb05ae0b6c7a58f31068a0d0c5278f57047e1572080c4ad097605e200ec273084a05d400385cb0536009c25f828108be16dc25680cb0b86007401184bb059a0b5c25a82d905b60b7405b821103b6064c7a58f511e623cfc7898ecd1d36166c08082e305ca13dc2938654832712b425d82d705b606344d08179857e1572003c42502ea1f7c0bc846d114e25bc21281750fbe11b416d82dd242a032c003841882f3109441881750fbe09cc0c988a7113205e432288af032e21dc1bf84990f12033c82f4179816e205c0bc85670aca21dc0cb88ae82f3121c0bc845483271094179886682f30b6c16e85e90bde485444c4175832617b4212816b019605d423f8179097e12b42e18273058e12640c982730c7e0544065887d035e2834451853b01421222163c63f05ae0b6c16e85b71e963d44798860b068a0f4c3d0874c82eb05d42f6819382d612fc25680cb084a170c01382d7002a0b6c442812d1106047c71983391c4905e62328461110905d60b582730196008c00a82d905b60b740ba86350c72110421c81a3088615841bb817924d905d616d82dd092e43dc22086370ac2110c0ba816b04e6032c01180150b3a05e605080bf0b3e0b1c31f81790cea1d3430581930b6e21fa0bcc2730c7e109406581791106182c3a487370bc2047c22942c7884a0b1c13980cb110a177c43b88af091619142b187210ce24c4a2cfc23f0b21167606582d905ba447c20a841c8ac305ac25f84ad019610942e1827300460b5c00a82d905b602e41da81970ac21ddc3c487730b6e406c1a890188ac310941da819708860544065842504e60b5c16d89a10a7645ec33a874d0ac2221431f917c8ac30b6c16b89a10a7636641bf8876892f0b6416e81a1082a032c20e4489819610940b584810b3901de3278076890b19143034425884e109424c44798822176a229c2730196114a212c42720f60b5c16d84250a81114e2e98822884f032c210439987ba37040c48e2c84e709cc0cb89a684e722ac16c82db04e629c41be887284e722ac1cb878481970b641cc82db05ba04240658272800f0b6416d82dd0c6a18dc003442585823cea1ccc41f01974d4c06541f58866163a0bac2d905b611e2065c4bf095a17140ba87bd0be607d43ff80b7102e0b2c212888f0912109c2298399114e11dc23487df113204642d18153019621da229c175084a17da213c02705ae005416e83ff057e0492212c41710ce0bcc45341f5895a0054109855f02ea22cc3de84bf0b8a009c00e802309760b5c25a82dd016e0834418827f03b610941ff8443073207d412581190fbe11dc4538647092e24cc38b424b9bae37cc1428dfa83eb02dc40b85f305b60b740fa8847024e226424382b70fbe046488e821b049510961098023097602dc1068817095a00542af8027024a167c44c83f3084a07d415b8846884b0b6c16e8427090a158421284528ac33b2c1428eb0890b3b241428eae88a73acc1428ecc884f0b6c16e8e4f1c9a0fcc2128e5084970b2c16d82dd1bbe37546f084270496436a1ccc1b30356229c23b87de85e7185c1cc88ae82ef0b6416d8a7082eb0bcc16584bf095a12ec25a81750f7216fc31f928d0e66114c3d884170f521224242871d230605da242c5650ace1ed40cb87a288a716fc94687330c7e0b2c16c82db090a261c3c6859f0f5a17ac38e85610ace17020bac453097e12b42e2862b02ea17740d982bf0c7e009c16b801505ba04942e783ff251a110c4bc45dd88a60bcc31581750c7e090c25f84ad0b8a009c16b801505ba18bc09285cf0fae0ffc946841708d21ccc30986050bb918be15f84528c5712fc25685c5002a009c0b5812508a60b5c16e83ff08862ad408c81ab0c5618fc2dc86a3239220a420b88248c5720bc88c82b5108905de2f5817685e718ac22980b70f2a16e431f82d905b6201c317880f082e202c09a91490e76))) (q (q (ReplayFast.packedGroup 6 0x39203cc0790a3918f62b081da8827084c2ad416f882605ba31dc63b023a047c45a463b9186046446e46319cd23dbc780462f865210e2315c6390b21104e14484128c4f088c10c8e508c3b1d1c77544a39cc63a9c10e8ef8875f128c28f83af08460cda30bc10b0351184e00f844a8c23159c13f460f81ea49b408a84188c17367c19f8edc8c0f18344c5891c8c0b00242ca9055233603e2004d20909ca00222fdc7fb1de20ce477245f7923224821c4c471071117ce27e92e28bdf0b2409991248bd70a9c39c45e180ce018c0d4457183463f647b6857106e90b861be82e08bbf135482545dd803e04aa2e7c0410a15173630c855c8b97170c95c8ac68b87150c67945c186660cc429a843c82fb03bc0be81a88b7f065c1834069a16a01a20c9d0b50325114e85a845288f742d423d4367a16a0d9a28bd0b50a2d15d685a8574898b42d426243a1a16a0e820b6d0b502d916ce85a8a688b5b42d43d545a9a16a28621fcd0b507f1169685a85a48b4742d4523459fa16a2b622ced0b51a8d166e85a925c8acf42d4857410da16a04321e8d0b507a1158e85a8f7c8ac342d48134541a16a3eb2293d0b51f8d142e85a8f9689ff42d437c44c3a16a18f20d4d0b503510f2e85a85a5079505f685a817d1f2d130685a8069060d12ee27b867e896f1a0c193c65123b10bd632681b924320c9c17a44b5801a43ba256c58113a5125e0208124891712e42558558890700348f8444185d60ba40068fb085bb1a3c1d280f30b221464220429794e60a246b54193807e0fe4014402586be3b9200dc4c1092e12dc2b6801b002601fc24185d3032600943ad879d07361ebc24c8591088614ec31187bb0b724a34995812c804b12b40128013052e01c4245812505ba1f22245c2b7058620cc0ca886285bb05dc24586d504c220cc15a87ea852f12b40bb81c5004a06fc0e18013052e12d4092875f0232092c12282dc896b0adc16184ba832712b40bb81c5004a06fc0e180131a5a12d409282c30326061c1308aed0b721e1a241c013003601fc2568177038a00940df87b70f06120c42e44c1895a05dc0e28025003606fc00987690f2e01fc40d848380e234b425a812504c2064a14bc7690eb6120c3c382c105720b0c3b1876b052e1d7a241c4ad038a00940df8013032a16e43b58e69056e120a25dc787032a1daa0c9c2c3057e0adc0c944b5838a06fc25a44b7803606fc25781c1096e004c25d44bf922a2162256c497003606fc25781c1096e004c25684bb8a3a207a256c56d09823fe42c84497895a125a25acd0d222a34ba256c37f0722212224bc77106f21dba245c1c5037e0464244ce0d1bfa0a146ec448784ea04646fe4483824a104a0c9c7fd03261f8a034c0691a9d11ee1e8818e88db036c014442f836a10ba0c4c5ed0311117e02c80ed204247721b3c52d09ca13f47bf800d001e0c1c184833506ce0be4194863c88ab474417d42b186520ac40b4445389fe287a003c0070a15112e00390f8833b001c0ce4329800e0ca217cc00705f10596003816481e7001c0794449800e3f5a220c00715f9109e00385ac82bf001c0af4157800e055a212c0070b99106600391708407001c10143d1800e432a1e2c00721210ed6003903c874b001c8194399800e403a1c4c0070e6104ee003813a86f7001c7ba4029800e00a2191c00709850a5e0a881190356174c0998275052e1aec35b86750d5a1b040b8828b04360a7a185d35b25350b8e1718f70860349b404f42f384a2090441f42e58442088c6dc42e38442088c6e9416f82de396216ec1c5037e07046f58dd485b718dc2c942d9807a2c0216bc5a906010b361fa91a2803b024400e42c7800e090c0bb903a857b18fc74042bb930a1aca139c90704d9097e18b9292832f034c34941938ff206543f3418982a216ca0bbc177031218a40cb81930712097c3bf4193832607040e1874110d906260c4817704be2274314819684bf07040e18740832f06240bb819304be065c3bd425f831205dc0c9839f071621a20cbc3870ee1064e06e857904bd06260e181c102ee45fc3a08629098206fc257899d0312112424c819308ea0c841b589570fee0e5c3b1419382ee18a40e081c30e8245fc26084af133a062424c844900263e0c0c9846b064226820c9c013095e3e0c0bb86290382070c3a0917f098226740c484990892150423f4189895e004c83d8499064211dc7c1818d134105e6206830882ef20043c9881102f205dc4018275032a4cf440a86b705861ab43e08119051d05e60c48179102906260c482c30f8106263c98179102a05ac2d881c5004a06fc0e1801302320494125818905821f846ec82170d92357a0c4c1c3038a16c40df824b050a0b043f082151bf905e62dc881082ef0adc15c82b50fc206fc0e186c90706255a0bac477031d04b630886270c1d0426241927a82030624049908a819713642658e648193269477783391dc102de6d18edd06ba3bc2013c4db0aa9008e1fe8a1d1bc900761198a94802b0c747614007800e0b6c16e8015032e00742118127106e0de4064401d803a005425f84ad019610942e184270932065c13982db05ba11fc01180b706a204047a380271b8d040616d82dd07a20e6205bc2d705b63c9c2db887706f2219a011c4250196007400a84bf095a170c213849908fe065c13982d70672) (ReplayFast.packedGroup 6 0x4af42f04159800e084c0f891b5024200540ac82b9058646cc14c913f0b4e076c25384b10ac2156430a8491044615cc017845e854328941318a5a82b3001c0f891b5002a084c09080e1238e431c07b83f90b3e18b42ec84a7096627ec11185c50922193c1628299030e15cc01782a102b1193e10982b70556169c05f802b08bd00560038ab30dc208547bd80148c5b15842cf41118b820442313c3e723310a8695b82891235088e15082231a15184e30d84c28bb3307c258859e890316e4171447d890211f41f281268b4f24bc70a43d189fe0f42265d3651c91085e6c082171c950b3e1678215085b0a0c1448eb6859f10b41438d1b1d1a0b3c741442d9a1e39b41678e6e87b710b41ed83d91e6e088c73e442d8c4e10b47ab44398a5610be2fc832288130a942ec83228743379418c83fc843310841ff8409083d081e0da842f0c5a169a003d051000d077e0ca8bd683b3275c0e7c9bb032a26b20accd2d1bca4b7492740d98b4a0ffa021c01504321a3a003c043000e084c1d04043800e084c0ac82b701b2010c0ef81ce81b3084c0038159056e197c7e08aff0586077487a81cf01b2003c10784b1060e351421f418f8872063c11286911eb1063e6dd8dd1099633c20acc213000e2bfc0ec81dd024210a457381590b463ff415c8621202e04420acc2130242001c0ee825d01aa131454a842915ce43ec87a81e915fe0764121867f044a05d434781590c26013485681cf094e12ac15c85db040e10040c746138c9e184c68384cb1c451a4674f8f370996357233fc2130242001c0ee825d01aa131454a842915ce43ec87a81e915fe076433f81751a8a0564348469789621b7a348c64f1ae6338c2658d688cff084c87a90ad0252129c25585db082e3da222bc32908ad184e6b982251c75073e12181770abe12a40e78613041d197e36e8ffe8c9f35841128dec8c4b0f4c1ee8dc888f329fc718446f9ad235d41a18d6c88733a7c1128d8e83b3084c00384e70abe003c0ec83a183ba0ac6090825883b319fc15c83a682eb114c18340998132388468283111c4d026604c831d061e33fa04cccfd062e386a003c6d3000e084c09090fb0132078c87a8e9d03b201fc02080450dae3da415882c302ea0e82158c2e522aa0c640acc1590232296c13388d884930b9481f81ba83b3084c090864f04b1063e3488f4482b322fc13389d281331b4c003824922aa3e6c04c82b705860c7c21f409983e2001c12484eb049e0764109812121f61b4c193815907ea0fdc1f782e3031e0ac400f80990cad0ac634b821302422a5426286250bb6159c9bc82078d9a16e432f418f864e13ac1098121082e063c04e809903524b8c237418f952a131431284110d860b120acc0070da6092419383cd03e213ac1278f9b22aa07640e98213024243ec24886e505ca1b3435482cf0ba6063c20f843905621ad402981590e6611d4946865e831f063c007801f040e02642858611058a06a49718411249e0f2e30a84c2831f105c54a84c507961034008818f0a7211be7c88f68849307c40ec821302421b4c00392590dda060415b82c308f2092421fc6cd0d52197c0ca8b8b04ce249221cd15910e10f2e204841103520ab41628169202e11bc21c43a18b8e1b1c17141598742168c2ed84c5098618540ac43a1848605dc1ff84ef0b4a0f2c815832902ca10fa158c24302ee3e94285903f074213fc1f584ef001e0ab40b482b1202e10e2193c6b902521b5a167c059059e3f7c3688267064d11e612784c5248606a425c84788ddb084c36980bc8ae72b342b9413d95ca02ec09e83f88a6b14d426146eb831e107a369c6d301810b9617292f28b5f102c2d746e980fa02fa124d00b0a0e0922373c3b702291b968aa8f9b063a0b949768d1e8dc32acc111868e8dbf12e42ed46dd8952490a36dc6450c8e2f5236bcfdd1abe08946f3442d87ba0f6c7974007800e084c0f18121270610b2369c2130242078c214442d885a0962365c52f06451aa65ae82671225198600f813c84b7394c10b8d8681bb04740a34007800e084c090866120e2037412d445f9bca34b422f924e8cc31394330400783e2075c0ec82130d52048400380dd81ba1b2a366c93d04ce2f6a365c21326823da2003c24302ee096c362800703523ed43658411081613142618207013a18644f2843b1fe11b2e0d4841d074204f408683fe8d8f1b1c365894f04ce3052365c71b04ce488a363c5bd0b7625b41338c3a831f090c0bb820f02761b0a0acc159040e063c16246c5855a02641d346c3855a06a2354cfc1042604843548a630d86402c24c8f688d87084c81846b98c76099c359d37709c204da354d03120e11a7e30c84c28d37139c2ae46998342057c0b6468fa6463c746a4830f1aa1005656a868f002a3492347c30f062234a22f8c55d0be20c8a345c0a9014e23622bac5170aea157232ccf951341132e32c826309951a1e04d86628cff139c90d467d88fa120419493c48ceb19d4688831f1cf119d618c831b1a2d060e0c181a88ce3375c72b82871c8d19a618b92dc8cc314bc10985588cbf24fc1338bdc800f168c00346598996099c9174657827a06a22a4c4e30a91195610992290962024410481f103b600349784651808a42a2265c05709ea00cc26586508ca7103c68146518d16145413090208c9f00fc93b40e5a4e6)) (q (ReplayFast.packedGroup 6 0xa2c2b9826326a6001c0b88051042604840f2842903d60a2c2b9826305fe0f34497861120aa44fc0f780e1058a0a840a18fcd06e6407c10986ab0b960eda131c6b304c60ed42468136876b047408f897080a305c41098121000e0144161818d056e0a8482a83b4876f0ff4148829709b23a3a1dac2ff084208641ff84c31502169430042af89aa13644628e8e84b7137430a85a880a3001c0b882130242096c0f2842903de431c8e38493225a0aec4c2873f09220142150c4dd0b46171212dc007042604840f2842902e20ae40f790c7238e124c15d89850e7e12442ac41718426048400381ef0a32146c0b882c3015a06340c080b120aa126417283830aba471c25c859d04b505c6003851b042604840f2842903de05c424c8591218e3dec31182a082e3084c09082af058a0b94904861f0c4618640b842e5842604842c842af800e07bc28d82130242079421482b90b223dec86382a1925e1b243088266853f0f34148d24f07fa34b4942924f07fa0c44696407989b601e2145c2ff2451096e2108029076a0edc15783fe8447130c293842e842b0854186829e841b44d436280cd0351064601f822282bf12d48864127815a0e0c2244007842604842c9800681cb0ce46e140438816049a00ac0ad0891001e02180e50426048400a8007032249cc0f4815f09d6131434b820c82bf084c0038191002a49cc185804301ca04840f484eb02be083410482a509520ae42e284810d21092620f926d223e03d4249841924aa0edc20a4191802a01f402180e503d2092412d84eb000e084c88f8191093205b45ed8ff705721624171425b8b0e45520c8d15509d6001c109911f01ea05b460f8319054e12a41728f85032109260728015042607a40218421000e13ac0af81c300fa048420f84c3082205b415382b704b60fdc124425ba23e03d43078193876e10620c8c4eb0386455400a80070426447c07a860f0632307c17284a922b9057e29b8290808700540f4825b02be03bc07281910386010c3d982c30b9e10e43ec419181ca005412d807b02be084c0f48121051603bc00382a10086107c16185cf0ae603bc2e7828b014210840c884a109861034208826d032644b487584128943028430a861b0bea0ffc9328197225a104e20986470942456a209c9ff02322a0a028c98505761cfc36d805117150a8615c918e851726bc9a983f909321074208861284b7005401f821304474af42b1845882bf00540f4815e83230edc205819282bf0054077807b01ca084c090800704b6010c0c882c50446057c7fb8498832302b40c68499083e12fc224415f802a039410980070242096c02181e301de00fc15b85cf04461264834819725fa13bc0af81c5074221620afc15f032206a408586108447005407782b70b9e039410980070242096c021803f083e088c145882b11521ecc3ec86a311590a2e0af813b0351088e1098121163e1cfc4c2822284b703bc01f81c3003a1a649148091098606a425884b90276176a0c8c15f03520acc31a85fd0bf20c8c3298508828717fc93e40e58322039416182b9028503960038191002a49cc231800703221a4407282130616048400a81e9055e1632072c2130322005420982c301c9088628b86008323064400a81e908262604109800705724294161829f04b60054036800701ea030c002858706320a845c58b5d13a6085e08c81ab02a217ba10ac217042a08846ca4225a4d64d5c73f4191a412005407782130242156c311861f0c320b0c24c84c30b9e08620b8c2190985050e00a806d000e19fc1858655031e04cc0b88275267a1aec35b866b0d5a1b040a1828b03220892265c4e309a2155a21cc1190ae50af61fc80be855f168c89142ad802e19820bcc1790a2d0a7e26582150442364a148c2af0415096e12d82150442365a0efcb8903be2d6a00ac015042610d2133c2c5239e10e41594015802a0b0c15b80070d1e063c348830b04c306540b8c171125a0984589417184ce098c47f4015800e1a3c00a82b90caa19fc0c7817106160a4413088e326c624b2148c90b14621b54589417184ce098c46988ff035602a40a8827502e219cc33786af0d7e0a2c112c215053d063e94a865e802b001c347869104260b142ad8015055a048418586550cfe071c57f81dd0c9e16e40c782910d621abc356866b0e921cd40a382bd0bc60c741128dba8d234bdc1338263121d1a3e00a80f88cff4b9413382631171195632a92e502324daa156c015000e07c427582ad055e18b232fc91f04c22c0a32ac26704c635e2327c5a31ff9156643a8bda8923098c4cd8af70fde2c8200ac0150096001c109923120b24ac4253843f8b3e07c2167ca07140a270c0ca89b480874adc2c28587042a3b3a00ac213059e3b04109801500920b3c95e9277017a156c05d82b707f23ffc21f84a70086103c1ed448d823228a2167c2cf0029117e5ee8b8b16ba06545ed43db80d20c22167cfff0956084c02492b1037e471c07b83f9083202fc15b818d030e09f424c86e68447088c5ee8b5d17b61a8c4e94223800e098c96881191335056661a848d16f50056003821302b207c48da8655252e088c0ed8561059e186430a8014859f056400381f1236a195410992970446076c4fd84a70966171400ac5730922005410980bd15ca4a2c15b827b07b60b3c1fe4223801a) (q (ReplayFast.packedGroup 6 0x10a42a24415883203d21dcc3b90c5d071608a81c4845312e41144409899a09aa171c2e30c610f8e00384a287c3001c30e43b580ae1a32089c5bd02250e6600388c0849f093c2ec437ba2fe112a1b9c46514f1080e180820286cb0c041cc4269800e09a2138c00704e10aae2d582aa867706bc3a842d9800e0b62180c629003507560dc81d4849b0b24126426b800e09aa178c3cd09c10b6e72d8ee5044e367a10bc0071bb2382c1138d64842337fc72d82831da508267738e5b051237fa0e2c02908320c02072c33b01c905be1208163042105b60b690651b5105b61ab83511dc9058e1538240818728044e08209140502b600f81632449007600e82c1003a02b40578605018607bc841816d0b22140421985fa82db08fc00e40c38d4e0072056c0f903de165405684991fee03e403680f5019a030c936907306ca00742a685511bee198c178909903de164c16d856b038a05bc13780050c0e40fc133816d077a16e45c789d7042e2d820b6c16d13a9099e1338a5c815b03e40f7859503c640e40f780ac83bf077c5ec42b3942e005c097425d84ba130a124d1b503e1043603e837b0276043420a40ada0e6260403e807b08620b6c88f859302ea15ac13792c1015a0922133ca4514be065451b42618aee0902072c481200a03920b7c2bf0039049e122849c81931024261401d803a078c0f290a307c5007600e80c903de14640b79083024e12649a9870901f2246482a862327d63f6c2c883e10565049e841812682df032428d851903d607bc00e8373093203e48639055031a0b140b782610bee04842c886c9125e18446fb826684c32b2454f8acb0d4628420b7c49901f2063481f8ff5218e246400e89890bee1aac0908261076a164208bc11702dd0dce5138127803a4ee2064c595019203e48ca81f0820f192413d40c986e6165408391c5241200742c9856907c214f43038ac9157a03242a4901d0c4600749c541078b2a01f403d810720ce123c8e7812686e703d483980cd0b2a007430286630b260f840f042b392422b2455e84a1157d07161b981c505650aae155827c894316ec80e415d855616b20adc15d02b508861898d5282b706940ad822089230c5473a448d896212e42ed852687b7114c1ed4481a00a36da224c165087510e600f809b08250fee0b2850287570eac1fd8d7e886f447c307442f8c863ef219dc35506760d346d944138ac6195a1fdc3ab12890ede6d58e6904363ab2056c02101590e9e0038d9f1cb6086c751438387063d0418f8d5087070c4c18a8d5886670634833428b851645ca106c00704190c9e19989a0861714dc26142e5a03e3efc26042a189d23dfa106c20d1dc90a46003892884bb13ec2ed420f9a1a39741888e5a824f03bc3ac8107234a049c833416d823233d2056c66319ed00760b6801d249205b400e80490426146c2af401d815a0074836924b04ba05b490480ad218e146c00e82130522157425c852b0a2e3fe4107818d030e126410c429184ba162c0b69209015a146407080070426187c31184d705720b0c48c85a7045a0a64148425d82da18140038fa3042b16442b48fd10bf5083600387cc815b084c00e816d03de165416d80ef00fa01ec95885930a5208341c1855d0956083c056818d0892126420f420f925e152a106c56d238a48240038623019105b607c81ef02da001c07a85930a52181421b81e0841306544d941e18c160d4419c8da282db05b407c41719d46367c10f8ee482db00740f4895680a3001c1fd401d803a01447bd836501823dec06880910a5e084c03e86ea80a3007410980511f824ab410640518426007429781e3207205c201dc03b1bb1007600e90390ade07942c7401d8426283ca088590800f084c003805100f2007206ac2b92149025628c858b09b6006c0f0832280a3025406a801d000e136c10981eb00a212643118ff715da3dac00e80070932188c8fa8519012a03542c584db042615d42ed8417081a085453b4051803a001c2c584db00a2084c20f8209097205b2104c5190b16136c00d8323225e14b428b840d06dd07862968693225d025600e800709b6084c1048a6d012a07841d34209803a084c00384db214a078615c8df6831f04cc8d0915882db173415240d58426001c028801d252e298c24c8421241214642c584db0036036419185171ff2086200ec209000e05b4109801d031e13ac09081e504ba035454a859b098a0b9402882ff0b52083c25582b70bb6105c193418f83d6001a00ec209000e05b4109812103ca096400e859b24b2131402882e5031e435417f85a9248612ac26e82b70572176c20b86b90d8e249a0c7c1e10092063a130c2a704fa12e4921420980a205b400381e521ea0b947b4418fa4ee09620b6c21300a20b94003818f03d613ac13082c3057205b410481a7001e142c32a86d684c3014418582130242001c34882a10901063e02882e50616084c00381eb252e063c1db85730caa0b0c15b82610d210ede1098051252e0c2c914918f095212e415b82b90b8a195434885b9124d03662d180d885270a4c26243b58aba24bc25c852b24490dce191908908310a2e7e1814280a30144479800680a301440c382130b4d098e32285e480a3001c02888f282e3307c07a40518426001c0b8805100f2098c0c6849884c701440b882130242001c0f2842903d6) (ReplayFast.packedGroup 6 0x431c060843e8c4b064c0f8862901820aac312462985820eee1dd819303e20aae06082aa877700741dd80090ab50eee0c983bb0182189612491c701c20af402580328777064c0f881c1238e431c84c82b5018203dc21f85e10c7a10647f9811507760efc20e461d958e0e4c5624009803a0024013461b89ca009a110c61b063e088230dcf43062a356a220c38d071e2ba21ffc00d14a90c162208417060900ce08b80071a5a045c1fe803307fd183e25384ef2186167a1ffcd2d1bca493c98e89db14f506fe00e82ba832703e402481bf2462183c30d83ff0932064c07b461b8c1e185e24c84208c2b2b2c54f8195155d183e8e380f9047201240c682bc8c170a9c26a460581ea033413c445388a60c22300c3c7232117f61fe834f052f0a5c78c8e8f050638fa157c2af1fc1043e08785fc8bff185429a45fd8a96263c30845f9804e09022fbcbdb14b621d45ea44ed89da46122f7c16323ce05ba170c2e126422ba22f2ced7050e382a2f1c1870a4517761a68ee48bb70d3c6774481800e12044ab45d986b20d0c71740cb8196396c2668ee28ba32734732445f99f2117c69d45cf91f216fe003929f15dd15ae28b856a8b57138c91685c48b532a8c56e8adf032a2ac22afc5ab06ed123e1fa9198888b123c2228a87089e29f20afc55f02bd0b6e00382da8577261415d419d888e0672247c45b091d093e0d1824e8387070c36542e589fa0b9222ac2d108a9025600e809482fb011c0be415d8c6e05720d0c007153a23ec1328af0813f06840d3809e8abf03b40758cea835f06cc0d744e189c20e4c1ca88f689c323d41cb8ae889ab043c13d448f88ca174222fc2891a1910968fa80268783045c155c2ab055218b21c3c8d914b60e2c52843219bca0c7c69641c5a0fe009a0afcd3501d23692093c1d70849009e01381ef00470b0426a802703d2123c01181270c1a09bc0af82b505320e820afc48f02be008c093860d04de09b4996823f01ea03342af4127804e057c03d807d0046078c0f4848f0582084c22f823f046a0ad415f90730b1203d4066826720e6447c93680e1024e0e1c24c84e107ca0c840e2438783be44b44c38386824f0f041fe8de5249e092c2c3812713a64ddc1a88d6088bf057c11f82bf20e604a41d982ba82bf009c0f482c103aa0ad415f827b02be0e8408b8de50b0e117a2b1c17f0ac5008e01381e903c6123c16090f5046a49ec12b805d221a0ad40ea827b0046379408b8587227616345ae81951715075600892de810f021c0ea446d88da0dd2247c48f0b52009c4c5823f20e516a6013806108b2123c4c5857912ea09bc0f0448f804e0b0424785a90bb10e1e0ef8bb5070e2f722d4c02700fa01842898321060e16fc0cb84a907f616a483944eb8ba604cc75f448f804e0184160851306121034114807f0082004422c927303d2448c163841709d6123c2bbc6110741123e53b8499057e123c30882b50886099c2ed83fd0aee500c28442c792c6173a100c201058d176628991a48b7f144c8ce85be8b5302bc09d849288e711cc8d8419d803647bc0ce440f881e107a25fc2ff097d095628391b4804f009c12a82351a8a141c2d4430f861e34fa2d4c23b0491141e80585a90a0e129c97d425584aa009e16082ff004d17462288c2e84ab08ec11f82c104aa3f0493785d084ab176416082b504760afc12a45db917e24fc49289131222236212ac1f1020e099c24c8ff7265a176c3fa8116820f46f414c8255020d176e45f893f12261a8c49e45d98b9e08fc9378fc1058208ec2e8c513087d0d9667c80eb19c504e61b28139058f0b1c12b45cf9ece0e5c9a745cd9176233445e8195119d16b63198fc3022d16ae06d81da85770aec1c989028b53402c283836513fa095a2cecd7b05ce367a2cdd06b06aa0d346cf4097812e198a2bbc5771cf911b606b846c87470dd406b83a2868b3c341a28db08b1f003c2ee409f813e04ea2bbc5771b15163649f8bdd07162ed20b4c45702d1162613e898f053115de1a28e848ae718d431c80c88ad7114c191455f8cc60392260c1a307b501a603481a90982035c014449183460dd21f8c3f1092234421f8c30d0636344a1f4c68b07d10b5616a8309002e036c1d1869287630c6c696413d87e20ec205dc0bb002e04f210fc007043d15660748d64843f382c6f8821f1ac90c2e1859242836b025c19a41af836a06bc45a43b18b460ec22abc00d0611019603282d48a97043c13f442d81a2307a125c24b085a19c21d9c3f3093106ee0dd83b31e5e0d5c6db454986720d443128d6c8a8b193490c453d830a06a229bc5811c1506060c081a88a6b129c823453181720afc05d452985ce37fa293c01d0ab504ae27f812a88f312ac8c2446f88de11e41a5835d1c39142600382e68a070aa408b44c59c021314776410f821e185a26bc4d7066900962818d9f004a3b82281c50306b20d6c6d445039df20d746d244819f2a02de24080b68a03272c08c8a5289d7184408b44e19492126226bc5310a691276280849c828f04640a344d589a22282262c2891cb9130e72f82891c0512262448e64897f17442aa44a382c60a02244ce0905123bfa08bc1170911105600f84148943128c2508da889470d5c19e8da289430cfc7784481890242cc6d4449d8e1a130a240c3430901123e1e784c289030d2c6cf444b8986))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc02940fb8a32019406cc3ab06d2493c2a4833c8193136c064817d01af1074234841e8193159c2d185a50bae0a9422b89f1079e03ec007801f25c601a204dc213000e0f5c0f04095812a007c00784990a32162c00e801b225e035c236869301364b8c00f800f003a006c03440958932146426d858b003a006c064809d012a12e491680d9066a44bc19486930b4215cc26040d989b6146404a84b90c2e12642c5801d0036057a04ac01d0192006c26d8519013a12642a0801d0036146426d83230a5a025489781a3068e1682064c2bf0c2e007400d82dd0b160324904908b01b1032600e801b05ba15342c584990a32032417c80d882bf06942b9841e8193153426d858b003a006c1f38f7f001a032431a83bf02be0cfc248843c82bf15342c5801d066a0dbc89740c989b646142a6858b218214ec00e801b034a111419a815f225e168403280c90bd206bc470895d12ca23243c58966835f0e340d7842f127d0be62c5801d0036136c1919057083e0be40d2833501c90ca62c5869e834b0ca40d28fca867f12cc7e5868707710cce0c382ec85f7185456442ed847202f216ac3f7218906662b3854a82fb0b54081c3a31a29027629585f080e70f742ef4037800e1cba011c4dd0a39000e1248243081100061998e7300e63a5c04e8f1709ea00046a18031063e0662000c103013a3c5c000831906260f92000c00100463c62000c3331ce605f401b8db10072386401e8f07000200ac081801b00e63a5c04e8f1709ea13342c085150e4619347c08003048642a4785836305f63c341b0809305da0aac2b883d082fb01cc74b809d1e2e13d419981991ce5040e0be81031e0d05f60398e97013a3c5c27a83331ce600f418c819882070ccc739809d1e2e133419f831f1a863b6400380231e320d1498789bd1c3236c4868810302f90d1604e8f171db2161c07083ea867f01cc74b809d1e2e13d41998e731f1a386401c81999db20406003923323b502760cc810101c202747c38f06813b0ccc73980731d2e07bc6a183511b620c6c26c8057013a3f7c91083cd069a084c93a8f1283330274023804f1b620d447834101813a06640808f068333415c04e4101869a0ce41a88f131e1a04046d8409d813a0f3419f8f0d03323f3c78341999c3206641ec8f13069e0d442158f19236236c219fc33f06723c1a19fcb1d013b3b640398e97066639cc04e8f0709b20ed40f78d42813b02748cd83451e1a137c82c833f1b610d166a180ed09be0ccc73990591b6203e400d8366846b0fac4de409d866639cc70c803900e63a5c78584f700b63b64003833d1e0e08d42698f192336350c076831500ea196c3268f8106c635f4786809d1d6d08d61998e731e163b6400380731d2e0cf4783805b046a466c6a1433d861a0b9a11ac00701da0d1204ecf95013a43d423140eb846a36fa039c4cb01c20ccc7398ed903ca3c5c0398f19067a3c1c07583191b6214241a683391e263c34080852d2352066219ec0731e32132c76c89811a86039c21f4073899603841998e731db2079478b80070a4e155c78580eb00e636c401c833d1c323c340c382ec8aaf149c03584cb01c23b6407580ed1b62350c025807e8a4f0d3c78344cb8996078c6a144cb80da07941998e731e2e3b64003931d1e16409425ec6850d4a12de134824304910d9e1b38f19137a16141f5c6850d4a09c21adc4cd204a0c5c25b4359862e47621a2c3150e5d0cce199823b04720fac78c433395fe3c1c1a28db10092465478c835906863c4c1998f0c868b028457f8f0706ba0d6c1a28f191e26139c1eb444194c6188c29343eb86ae36c2055c42b0155008e01181e903de39cc78b83eb1db21ca434482d9243e3c1c21fd2091b61008e4c081ef1e2e0074783802306323b6420cc0070b0e2b1a1f5c3eb03c63a5a1f5ced9099a13d48ed91dd06320f9678586511e0d0f6e0f48032877f032422943bb85d20bac2538556868f10341ed43418682176470f83471c390e2601b803119cd0446088850a86f3074c87a429d853a3fb21b8ca1106e200741c888d086e30e3c50d412387d64622088c12306e20104023926f255a124c094903f009e011c00783eb02210dc6020804f003a009c01982e58c3e132a091c0410586048c16bc5c70065008625e8021066d0aae02e80de853f1214556425d8ea63b92119cee71a760c7477f41c187ee04a20c5c133035619143f64033806603e2082cdab06ba3b9a059cadb0a222b7203cc4410c3900ce019818702523854082810309260ecc0df403381f202cc01981eb003a0704119801d078e0ae413e82ff058601e482a80a121063f4417293530d5617ec0038a11157e26240c58a9e838300740e08233a18e471c24982ba8383415400e8079055e0bfc070908305ca03dc24c80c1183e063438982c5125e18440a1829f08fd02ce11980af016600cc0f2801d06e20f1c15a827d0382107c09d90c701ee1b9c20c41c1803a0f1c13e82c106e249ec05a80b321061c4c86391c701ee126420c811507ca07041df847e8383169416b825c83270e3c1bc8ad0816300744e9839313a100ce07c83bb05860eec060819303e2007405a855b01c202c41558249006502c61dd80b1032607c40e080f7218e1784060801d016a156c21f82b70c7a183c7f983891f050eee1dd81930c4a07c430c8561087f) (ReplayFast.packedGroup 6 0x4360688177026e07b403d81e30852060c2bd8639021a10720f6c0b303a20b5c068807d03da078c99341eda18a00742ad81fb056e07b42f341fba18a00742ad85a903db07a40f190f50901074616082c30bce0ae406881d103d2078c86290f504ae4dec04f848083a30b0416185e7003a1acc15c80d101e24dec49781dd0066150c003861f229a399c1418ed68167074400e80b3084207b42e381e7000507b600e8adb000e0ae463f81fa816700740f682c303fa001c059837115ba062c55141fd857200740fd86010c3e38247058543016507ee068801d02e63824059803307b6078c12b937b013e085a0f6c5c700064a6400385c701a20b5c1ed81e3022e182c12b41d1803a0b042e3800303a2079e9118c1483a30b042e38003071e29da0b9c1ef006501669088059244d00061418000828f04640a381ab02e5070e5d5837f126902ce0598abe835f001c0d741a5834a2b1a0d7ca9311de099456341a58146296a064c0c9057506660d592f8824f0adc1b8401f801e007c0934183801e060a0c2c56f01cd060e00f8200824f049c1bd40cfa1b2033a0bec53b0b2905a616080bc81970654544408b92a214fc4a64049809207441ed402b84260074015842d05fe00ac0778213049e07c2015c0ef0522001c10980d3019a0384151802b0116083418d85fb069e0d341988e671c160f8c26c842b1dea0f4c7ef805703ca3a4a045d055005703bc019802b031a0f8c8bc834d041900ae077829107320c7c003821301a2069c07082bd049200ac02583e104be032c10680590802022c7ef4167a10602e2029c70b063e014a0afc2d10975042e00e827b055216240858492827b04f437b8d86827b057c166813c82bf3e346b9413d8512374208ac6390c21040612882b281f708fc22040eb8aa2186a04fc01d013d03a62fa845c81cf164c032859081b30ad413040d58ada032600e912e818319143208bde815b284c99e409f815a027c00480c901221ba406040c99fd602b688782c101a9027e161910e810b0fbc24c40539a0a0c6467e402d85123cd2001c02d1c7e000c06c402d800600b47128351047e35da016c0031c4a00b402980fb0065016e2ad848b15ca483405e405380063894016835106720d342ad8d771c6638e423980bc806f00c40e492210d020e2c2a2400380a600dc001805b20aa00b407c8962806f000c02d8d0909be00b401b805908ce38aa01bc00300b6342482a8d7701d2137c7bf80110dee37a47ad802d00ea196c32e86950d0626f471f80370936127c04f80ad1bf602140fe827705360004140848b058208a2056c00309be00b4075409f805a084c10d809e806f000c02d8d09006e3832029c00309be3dfc007800d0dee37a482a8d7705d2016c684802d00a602b471f89bd0d02193420b918b0a3a0bfc1a58e2b09e238cc02c91ba815b000c26f802d097d014e00184df1efe003417480531c5613f480140538006016c18a8d088007000c6bb92091c7e4ad41a98e388007000c68489811c7e014c1af8e3880a7000c4d18d08800738340298d771c7a482471f8583000e01b437b8de90062000a029ce3d01ce0284036802d01f20c7c2c3893a805b00b471f80531aee02b40808d091c1a014c6bb80e7005a38fc2be86f7046a37a2029c0531c4a4154016859480a70454016c02d1aee014c90480c91c49014e0328e3d1c1a001c0808d09003a0c7c997402d82023424706802d042615f40328e3d047637a41ad90251c561a1435280e7096d00b60808d09003a014c71e802d1bd2383400380e715fe4b84712402d820234240298e3d038e00b42be8e0d000e000e1ad80031c55014e0508052820304f40808e24827b260402d859482030b7c09e8e2b0202018400e8458827b07a46f48e2500b638f42be8e0d007a13340038745215622c2064c0c9022b0d3c71f40c9819204061a88d768193084c064823d046e37a470684d9007a040468480ed006e01640e48065097a38aa080c03d1c1a032402d8e3d020213cc27a8e2b04aa37ba07dc0fb0192016c71e84191c1903ee1a8834f1aee08fc71f40c986360c646848e3d00b703248cd8e2503ce38346f782d90d0219347c080fb24fe38ac186805b09ee0d8c6be8e331f2a37ea07dd19b1c4a38340f38def05b21a047c090f501f638fc03281151aee3dec6fd824503f638ac27e8a3c822b466c1a88e2481f7466c06cc34f1c4903260f68de8815b0d74712409f9b7e37ea04ed1cf245a15740e1852d04aa402c2af409b88b246bc02e805f030501a6034854f00ca1bdc8c281f11efe00342c99051025d01a631180650aa601a42c981210b3502562c9856d0c0d01a600e85531d8101960298095003a298a029c095265a007400d858b09b6146404a91f503d6026c9008623027a014c16e8323013a15d4296806500d20fb40f783470d560bea034c05300d20adc13e4069812a136c90086230b16014c00e801b05ba1464191809d0a5a01942ba867d068e0dbc1628a430c220664056938680cb0614162847d02ce11fc20b848c80a7014c2c584db0a320254311813d0ace12e4922818500ca16948fa81eb01360362032c1a30d26007400d8065203e175c4e38017044605a2029c0950c46162c2b385a5027a136c900801d003614648fa81eb0136032407d809f25c604540f7805300d1027e00d85b3013e)) (q (ReplayFast.packedGroup 6 0x8401980f700da0afc08880a10012027c160801d01921cfc15a849901a600542218ff701a206a40a6801d052e37941d0814709590346221801d0e7e04c49478297022e16141674033813e068c07780d10065035e29a81da81a7042c06884d4819f0084160801d057e2a2c15a8ba718762e0c058c1190266174c13a93b50331010e5c58a5b0a8e2d72015c38d00420b04015804305360afc1334043856a0afc522402b80420b0401582b5171e261c5c6402b892a00740a881b30142010c99b849501610086010802a813f00741e3817304b6414a015c02b013e007484182e0817f49c494c4033806607c42cf85ff0c59027e24c8ff7004200ca04bc0d708a609ca015c2130056008407c402b812e027c109802b004203da04bc097017e255c01580f6817f025c1098033003a0b9204bc2130041013602681228123010403f80190082049203ec24f0a01008601080c901a601f4839841f065a4ac40d48421081e349c2058273017e11c4048404396ba0e4c5ad40218086033c0748129218a07a404b807d020641cc24085e708de1264839846b0662008420a410380fa0af40848499020610440f6404381d2431406781e9012e01f424c847f058a043c15e906900860422087c5c70252007483984810bce000c0c98a7681d3105c24c8469019e4d4c16281e3012e01f4084907301d24bf44d04109817e0ab415e40e9860603a2081c16d20d217ea074c01d1f2a042421c810f02860cc204bc01d0ab64d6404b40e5876604a204bc98101d200742ad80f520e6188c04b80e481d300742ad82c300fa0af405f85a708422604156861f0c46451206dc5c704a102ee0d581ad0b99022e1ab813c8023012c8628fcf00260b34175813705d241fc110801109560e0c1e4859512c603a405d808b0b6e0e441c7896881170e4404540bb87220e3c4b5404b81b6012c1f783e7002615b424c83750176068c21e8635034e004c39240bb8026012c2b683750b4206d425884a904be012c00985a10ada040c2ca404b8096021400a81b2809702141634015802a416405d84ab02ca012a06dc0850191012e00a89a320b212bc86283e70096004c25480db02ae02ec03d844914e2007427682d50542415408b924f1bca032439f858706264d4c5e78bdd02cf274c3c58bda82cb03bc2a54157833a3f34048807b02c9036e00980150176268c86283e720b212bc0ab809104e606fc00a80cf0177005402592730a61024621e843b0c6e024c13685c0802b012c15080330dee005405d808d0122005c82a81f120b2129c0ed904d058d02ee0258530811f0ab41fc4015809600548f780b9088e023c046909d082e195a00ad09d0096105c15f80ba8027036c0099059094e4b8c25784a9213a482495a804b04ee0b342ca816700c20a34328925501de00542498165032e0984920844482cf0b3413b80132412036c2ca8033058d036e182801320b2129c84e84170612036c00b828d25c6012c0c0816680270b3437b817d0502004c1f7841b20fe3e3411b4013846a13947bf800d002605d40bc82770eaa09dc78d859282eb18642298175081a1a7c2b5856d0582122a0bcc51302f2155211acf8d046908de7a98e87051238d211ac17d0dee0b3411b8355050205f437b82cd1d123d5c7a7841b07ee08d2140c40707ce0eea130c17d059a3d5c37b8e8905aa08d20bec27704c20a040be82c68503098414081b2851b461425391a484c30214130428184c2021413082770a76165482c84a725c612bc254804b07ee1bdc16680c9058e034c0198061032e15e41378405084e045a0cbd2e300c2469492a8417058e124c1fd819684ef137c27e825e84c31bdc166909d05d20bac20d89f5094e0034184840704c20d5c6c2426186ae37241448d6e84bf003c28e4023801e008a12bc129000509462de8002849f047408f8972849b109424c419fa17e067a124c00f0b29091600781f0847b0bcc1374145828a23aa114c229247108561a18e5e806300c446d406599fa0a246a5400f816601940078fa3042a05b2076c0ed0ab108de6c48d750512374a11ac2891c6d003e0328f87001e415428d8519046a18ac059849d094108d60328fa2824b158c092421581660852114c2b9232d088e27483f50b91086e00e801b0749083676b8e670506382a002c0050499038e00280e28403001438f41fd800a19e20cfc0050cf500ee002819e807300e401d8e5a807300f401c8dfe83f707ec2ee8ef883f70d3c1a98ee083db048430941d189fe43420d9c0f501a606fa0bbc007076d051645b81b3026605dc38b81d111f60b0c1b88119028a199435a82b9264a4cf20e8c33b06e20adc0ca88ec82ef191c0d98932826f351420d8d4c825718dc1e78692816710cc07340ad963602b448280b3070a2c92059c0b3166603c62b680e681672c6c59a80ad120a2bec242899e815b02b40f7801d0c0200ca056c0b3026e03c405682c105860ae454b8a29161a042c57d8007090d02b6078812b003a02cc5998b350c8a04dc2e38b370b72000c58d85111d1a0a0c0568afa81e302cc09480f10586034c2e38b2500662c6c0678381166104ae09580b3166a00745998511163504ae0e380b3166a04ac1ed82b90b622bec1468b0c8257171c1ed40b381a203c4059410d8c82458a078c12b0082011c07840b3826e02cc08681d105ad) (ReplayFast.packedGroup 6 0x46400185b90b1a0b0415c8aaf000e23bc56486d5153d018e00382c3057e0bea024c0070cee262415a8066807b001c02484e1000e01244c481af153e04cc87a81d311de06c40868ac90c8a174c8ac93fb0d6e2afc39693530b962b2c5508615025a0adc232803c8093018c0ff82bf201607cc03382c1009201a408c806b16be03345c6406b823201ac1b980a508ca05ec5c5406b96c21b545c7406782920b040ec406380c60b0406940638cee180c15f8067056a0464031806901c604cc57b826516b901a6489893d124a065449f406791b2296c1328a2480c72e2c49282651611017e006824880b70b4c0434047a3b219a4391837f06d900a608e8250803b0ad494e401b8c42126200cc01b021a00645378009129a028c00381290d6601c200dc01b0582305a00dc6030032079c2e381290d66000a00cc019057e2b6a00cc00704260b0c197855b0586079c2e38f00802f103420e400d8052006c00680190a5e0adc105400d80520b0c00d922d01be00342728046801b017c00680290586006c916912300c6037c007801d00b60e9c07a8177002e0c64897940f14ed003601482c3003648b48e79123001a018c06f800f00b6005c183802715420ef202dc029030e016a006c01b01be0074241800c80c7006c09080e701bd017e00d80df00520b0c91684e7008f086c0734019830a037a00bc0f101bd003600c8017001a037c00d90bb048a01ac023866314aa00a416180df001e009c03d81e0808f006c06f8019001a42ec122806b00ce018c01482c30ada02741bb84a91eda06a200dc2bf0051006601482bf00ba017c01480190a7a126200cc029058648b406f801d01220ffc02f805d002e006c00c85ab0a7a032423d82190ada056a014c0df001e00a40348095008e037c007801d0eaa290c06c409581be02cc06f8095003a025c93991af01be012c00781e10eaa198a04bc0690476037c03480950096003c48e83cd0aa6084c122809701be007422380fa812f16742cd83511fea082204ac0df20fe003c00e80970b2602cc2b68094812f01a406f907f0aa603ac00e801b001e03e407980b3045a18cc201847e80d301a406f809701aa039a04bc0df003a02f406f80e70242044400784310a2e414424c80971fee048c34d800f01ce04843aa860709323fdc04b905108620074122927303aa0a4c15585030826105c53b8177013d048e0ee83c08223139406f800f0aba15a42c940fb81ce061409740f981f2171a06fc009058e09342ad8069a6b201a406dc009058d036625a850b05de037a05fc60301b5016e08b80bf0012016a05fc0fb047e0074572811502ba12642a08028813f02fc04f40b5816a0c3c6a040b586220c747844071817a3592015c0bd1b4900a606a8592804f18346a281e900e244e409180290056009c05a4029824601c489c8d4503d249cc0148121004e036408885f881b33514038913902460aec04d84988053351493981d500e244e418081e30052096401f80d9064e01c40919139000e009c98f810c82474144038c26f01ce35140f4826f00120754308822500e20afc24b83a10246006c16082b51fee1344115849908da3da2038c12303aa09bc003810d00e214440c88091037618447fb924c8247075413781e9004e02441728576816b02d432c85f8816b02d4027411181b20c9a04ac0950385043e2ed8ce8821b0434161837115520ae44c88aef01622ada086caf11552264457786a3032a4aba085c32f15b60cbc29f8ade821306b405280d0820719b48f54023804614d427d84f9079500a601481d706f5036629780d881f3154c0e240f78372057a01ec00706e100c601e8030806f0c5401b405b847e016a07ac0070ba103be05e8da881d3012c7e740e589d244a2068c53f0219013e00491ae808f0afc09483f301a2013c023859a81bb128c25c816e81b314e44d040d397ba24fc1328b2281a302cc061804f008e009c067d32d0375033609980e281870484073809700d902be47d899515962bc414f8af2812f4cb424c4071800e173a024c2b50582099a021c007009201c4021839b028901c602180490b7218fc003809711ea06c403884eb154d010e00380970085012604b80070056012204bc0070c0600ac0578097155623e409990b70b7e199433386b50e061ab40668ae3082e02fc06140cd8baa1cac8b6837915a5030e2e38add013e047415b828f157102be01580070c7e16e405781b100e21b642758aa5082e2a8c0a580dd0a224b24554853b006502be00388eb032a1a8c09388ec813f179c12b4097800e00741c888f880f701ec00382b705f501ee003801d11de0dc40d68ac9159618fc5508989130e046456291c900662b042d5841704ad01e6036800f086901b6015800709c1012647c839b15d5010e00e80788067003c0fa40098012423c015c00900924234004402184ea0012004c02121320afc160801d001200ac1b580f9036603d488f8feb048218140f180e5019a03642f7844b096212e40cd8436805701b4010803301ee01ec05782bf05820ad40158499008604ac04b841708fd00ae010802b0582007406181df071e0564067404380420ad4069803301ee01ec15f8111015e002404f909900560b0400e80430932129420f8a81078a04ec0b04043802a034c00e8ff7052e0e8408b858517b62f7402181ce80db))) (q (q (ReplayFast.packedGroup 6 0xd6401d8083011236a41188eaa8077031418b84f500ae06e401d86a107160f7c22a81f71fd901de2cc84c90c9a1bcc07b8711037a147c192836108460cdc7784063809634e404c81eb1dfa004c775831705a2077474980570372123c78084c91c1600bc8e0865b0c9a1bcc38882fd06c2018c03b8081013a3bd42cc83d5037a03dc17a83af1de1027604c848f1e023f0c2f2406381fe03f403140999cce382c144820d00f63c02031ced71f863bd2025c04b02da018c0fd4093801205b2047c3970b76038a046c38f072216ec05f408780222472028c087043e0f7402840418082051a03ec00d094501a6109832a80b30c5c02c40538482014c034407385e20e74093406d89c608a2035d2d10a6e3822029c4d504a60a6201fd2a7022100de01b810f06ae352201bc351021d00ce06a80d7006e00cc01cc05f016500ce39e85d30066098a01bc6bd01ae03540758133267a00dc0818098806f0adc13a80f880671444072402b8046014a00fc39701cd003e16180bc8013003c004818d001a0afc019849900d9003e0048015031a00340fd4009802a002409580bd0472003400f820d001e013c05e8239006e007c01c802b03e2048c0ed812f094e12cc28283cb0b89007e05e8239006e013c00781f1001204ac08d8123003e00ac1a44039825602f411c8009022d00de004800f009e2472007c12b0012013c0918023006e248400780db2316003c8c684170c660e3c00c40378012003c06d80bd0472003401182af03ca04ac01c804f0426049408d8123009a00dc7338e451bb239a4720852500d6462c20b807c806f008c00681c90d021bcc1e3803f1bfe3b9c01b918b231a1004039403f85ce0f34319897b052a17ea01bcedb1d2200dc69840318a523762015c125201602f411c812b001200ac1a78210805704ac05e82390012084c08d801f04fe3f0c91d84b90c663f4410482e70429007e05e8213023600347728e6705ce48ec12e4009817a0b0400a812b017a08e4092811b001200fc15a827b003e07c401e82550055007e08d80bd056a09ec0068015025608e401185fc801302f415a80b9011e02e404680bd047204940918149009e0024011809d209a402c7fb80a88013013c00a812b0062024c0468081017a08e410981250142003415781c90d021a1434a86a507f213540988033001202ec00f814b0c7218dc2d740bb829a02ec068414d829e099451a814d14660654510414f813203240ab8195019903460a7826902ae0b2c068815101d6110c08c834082af03e429f829682a305440cf82470495053e132814d01a22c1c5a686d5135505360fc824a80130abc01881b701020284138826b0596031c065800901760532004c0930886119422d8341001230da065ca3f1516032c525414d833e05440a788411386192c0378d2c829700340c1820303ca13ba004c417003200241c8803c8293005405c812307f201fc01e80bd04720fc42f9867480e73b7c31983ac80d7396c0068e67099e39741078073050e1b3c72c80f70b2e09fa004c00900d50076004801c828f0024878409180120242057c009015d004600480108177002405d414580124bba0a1c009066504f600492968277002432841378012178a09ac009034104b600481d4825700242914127801218ea092c00914d5048e0048446823f002422c411d801249ca08dc00923dd02e600480b8817b002405e4113801223fa03fc00900fd044600488b681f7002449640f9801224c207ac009117903ce00488e881e3002447e40ef80122422075c009119d039e004893481cb002449f40e3801224f2070c0091219037e00488ba81b3002446640d78012248a06ac00912d9034e00488d6819b002446a40c98012239205fc00912d102d6004891e816700244b540ad8012242a04cc00911cd00ae5598099050600aa054c499057502960048168813b035c0f8409b8b02022a038d2430a660c2a035c8cb0236238a031c0090135013602f8028809307a457f891c805702d47828f03062e34f2014c0290092296a014c009127600a45ea802b00320b0c5ee820717b501260148bd5005600640b5811f17b640d405285f6805300ac00c803d17b616ec0248bdd0b8e018c0148a5b023e002405f893b252e06946d5402980c62b1c01580490b8e2f745ed80190b76003401e89d300523a640bf81870b1e3bec1718051089a013454a843d179d018e15f806314b5012616082c314b62f6c01580190b7600f400483e9017a11846d293eb1b5500ae00482c700e22f3c024802b08ee0b0c5ee803d0ab6172c2278ef8805701c40248ac7179e00f452d806b17ba11d40048451015200aa038c071013a1c245ee409d80e2105c5e38603013a2f6c31f82b7057e2e2c2e585ed0b721824969409d813a01c6038839517a902960a882b91715027652d806300d5025e00482ec8097012c86240959cce0d3c72d4087800e05c203dc3f501c9018e043807a8093018c5e781670091021e00480a5127501ee03d8151056a2e2a03dc07b00320ad41608b8b17ba044c5ae407b882e2f1c4e98135266901ae0358071801224ea035c16b0c0600f407081a50ab6172c07740698bde090410291e8807b002401e4067882e02b2031c2c117b9012615f8a5a807b02cc01e804900c6019c1c34063856e018a033d13b1ed212647fb932d000e) (ReplayFast.packedGroup 6 0xf4026806300160044002401f800e007c03b400f801e0034018803d001602640404031801e003418d802f006d003e0e38209007a001c007801f83ca02e413e82a7056a0ae4158801e801f071c104803d00620c7c007403180ca00be00e802f230e00bc4c081c700620a5c0008003050a0d5c0048d6680030a240004031801200bc0228981038e0bac8c280690956058c13e402f8012078c0f7802f000e071c041803d006201e400880af0086005a018c11d001a0b0429a84d104f243d492a8026805f00bc04881c7022e00f40f783a0805f04b491d8091025a001c0e3861104f60ad4090809900ee16b4018402d81da0d92015c0a7014200e40ca80ac804b00cc06480cd032a034a010c021056a00ac01082b5000e02fc54980471535008601d8021000e00b44d58025135100b600882c1011900960ca8996804300ec0108025169a00bc15f8a3501622c1a012c02d00220092010c007004200fc01682bf153100fe010803f00820e4c51740418076008401f8393021203ba01fc09d072a01d2010c03b007e02a431f8041004100fe01d803f01c2001c54d82bf021228ca023c0f3090a2a3a020c2bf0b7206540788a21036204640c491c925d100fe01d803f057e06540788109144100fe00380f3073a2a4a01dc03b022606b458a803f005a2c4458b808b0c8a266408c85b915ea472437f8067161d00fe008802d162100ee51182bf000e2a42017c007153900b61ca8393013900ae0038982804b0b040038a98803b00ec00e80c2803f02fc05a8043007d0076006801d057e4cb40e081ba803b0afc09540058a7e001200dc1d11bc900662e3809e802f00841cb801380260b0407580d9056a03d40ca80de8027001c0884011a6a6005c00682c3002200648cc801500263f3c02681291eb60df41cb809b024e341c71480591c750066161800d0032004400d80a50752023c02640118032005c161812900be0044039802b0005006600c838f003e006200bc2c3001a126423a846b1346047402781ef003a268401e84d7002e009a010c007017d003e0168e20800f0034004802f001e00841e680070b8e0b8a003c025000e002c2d88046804300bc0208217000e002c007904904260082020c02f004a0b6c4ab80070016084c0248041242602da024c02f000e0d741418d7a805f01240a18007001a00bc0054049801a001c005800f0166012400382f700ed0126006800f0426001c0058023009202ca010c069004101060038040808f011c017c53b000e00ba023c0070a7625ec3198051015602da020ce59044e3672012c007008d00862a18018803b011c0b6400f801a003c1618089017a001c2a1800a801f0b0c0038213001a0074005800f004224bc04b8dd9022e087408a8df1054e01c2010c007001a002c1098d65042e2bfc1ae8dfe801f001c31080930426003a00ec2c3011204a2002c9d700422e3c002801d019e2f64072803d004a297c15a8119159633e4051813d19cd007600680cf17b207a408e802514be010415a801d0232085c5654021800a03940d88b6122422d8413a933d17bd0016072806f018e00145e980c1171e055407281b116c200845ef40c1800a2f4c03780e5018e013416581b116c22f7c0608133126607f40a982b714bd00160378005171e03940d880cf17b201345b08bdf0182174c099893327f61a745e08fed08d207cc145400580de0394063804d0aca0b2c0d88b6117be03042e982751266001434e829d040101be072806f0362033c5ec886510c2013401e8b61004a2f7c06082c90ba604cc0068a5f001604640c58933273e063c286850f0afe08042da852124a1033e24a80628127011c2cd402581a2003404984770012011c01240938586034415f85c7001a002c0678009018a16ec0148e99012503461618007057e02ba046c0bf01e60e7c54c4087801a002c02580870b020132043c047001a002c1a78ee28097021c011804b01d201da02fc05f0119032e02f80ca80e7017c039401980be0062067c05f0215031602f832a817f017c08640af80be02ba05ec05f0d6502ee02f82ce8173017c1e340b580be04d2059c05f0b8502b602f80fa8153017c5a440a780be02fa050c05f0169027602f80ac8117017c589407580be2d0a023c07506ae027405080150116131c37b8013134635ec6d08ce70712026c00880468117022c050c3c3013b0d5c1a980151b4902661448028812736ac1af8efa80d3017c044800d0126001c005800900d2172c04c85430166020c0538aff1b5635ec14483f71ac9026600480070b7200a4171809115fe07ac11940938126017c086838f0079024e0318009010a020a044c05f26a6036a041c00d02d902061ae8d6480ef01dc0f5807703de082418d845e80ef01dc1048319091101de0f4891c80eb00340054029805200340058009020900a6074805f0dee00340058eff0b0200a418f83131a7604ec262406380be036a02bc23d0b45012e0069057026e033a01dc00d026e00be7c6816c8017002c7c6816d026e002e04980990016189c77a400b809634e404c81eb1dfa004c77582d103ba3a4c02b81b9091e3c042648e0b005e03fc01d864b0016196c39186e323c500ee04c848f1e0216640258d391c16018c0a0813f03d63bf40098eeb062e0774749805709922bfc0178ca3010201dc32d872300ea)) (q (ReplayFast.packedGroup 4 0x7740e581cd047208bc0018021007e009c20f80850839000e15a82bf05820034001806b005602ea001c049004a099400940018002008c00080e903de000c01e800501d2007a002c3b107f9000e004800d01d205b2000c00f002a003c0008005230e000a002c001007a001400c8320800b003c000803d028a04ec02e800515c2006a002c12d0009003e0068001007a009c01b8061023e00ea002c47900f90006002804b001e461c006800080330034023400f800a045c0068077002a09040b1800f03e2040414c400f83c600cc00c84f500ee01140188117001a005412085eb001e03fc017803500520474096807f0082015401c805b1f2a130a002c00d000900ae15a802525a200b40154025809204641328024809302ec08c80ca808f0ad4029400180020252020c24301b900862838020807f04e4010403b800249e201cd0f5004100de000867480670004732403180023762017c0011af500660008e40801f0004730400383e2003402b82228003000400e80031fee003400481ba800700340048018800300740068015059a071c0078001052e000c14283571acd00660078001038e0a5c00183fd050a0d746b3400f801e01ec00780e9038e00bc0f88007020e0ae415a82b700d20062007c01d0012003c7fb806d0375003e004800e800b) (q (ReplayFast.packedGroup 1 0x7400485b900523fd424c4009801e0034004800a801f004403140018002005a004c001018900160008042800702bc000c01d000207a40f58087007a) (ReplayFast.packedGroup 0 0xc004803d000a0002001c007001e000a004c00f00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31998 : (runProg 6 (evenMask 217) (s31998,get4 s31998 0) p31998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h84 h88 h90 h92 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4318 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1052,(R (R Z5052 u76 76) u124 124),Z1052,Z1052⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,⟨Z3175,(R Z7086 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z194,(R Z4666 u124 124),Z194,Z194⟩,⟨(R Z1286 u90 90),Z5186,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2400 u102 102),Z6167,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3488,Z7263,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z426 1),(R Z4803 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1809,(R Z5439 u91 91),Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z6740,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3713,(R Z7566 u88 88),Z3713,Z3713⟩⟩,⟨⟨(R u94 Z705 94),(R Z4920 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u40 Z2035 40),(R (R Z5650 u91 91) u124 124),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2871 40),Z6908,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4442 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5089 u91 91),Z1088,Z1088⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z5857,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R u94 Z3222 94),Z7134,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z247,(R Z4714 u124 124),Z247,Z247⟩,⟨(R Z1469 u30 30),(R Z5344 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2514 49),(R Z6391 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3542,(R Z7398 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z492,(R (R Z4836 u91 91) u124 124),Z492,Z492⟩,⟨Z1871,(R (R Z5471 u100 100) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2705 49),(R Z6779 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3773,Z7742,Z3773,Z3773⟩⟩,⟨⟨(R u79 Z747 79),(R Z4960 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z2055 40),(R Z5703 u124 124),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u113 Z2946 113),(R Z6950 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4503,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1125 u88 88),(R (R Z5125 u91 91) u124 124),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2347,Z5963,Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7174 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4743 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5376 u100 100),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3591,Z7452,Z3591,Z3591⟩⟩,⟨⟨Z576,Z4879,Z576,Z576⟩,⟨(R u38 Z1929 38),Z5502,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2768,Z6815,Z2768,Z2768⟩,⟨Z3868,Z7794,Z3868,Z3868⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4998 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2125,(R Z5773 u100 100),Z2125,Z2125⟩,⟨Z3008,Z7010,Z3008,Z3008⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4585 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1185,Z5165,Z1185,Z1185⟩,⟨(R u38 Z2366 38),Z6067,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3359,(R Z7209 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z353,Z4764,Z353,Z353⟩,⟨(R u38 Z1723 38),Z5405,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2571 113),Z6711,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3649,(R Z7527 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z657 79),(R Z4896 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,(R (R Z5616 u91 91) u100 100),Z1977,Z1977⟩,⟨Z2806,Z6885,Z2806,Z2806⟩,Z3980⟩,⟨⟨(R u84 Z1000 84),(R Z5033 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2159 u44 44),Z5817,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7047,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4340,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,(R (R Z5056 u76 76) u124 124),Z1070,Z1070⟩,⟨(R u108 Z2218 108),Z5839,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3199 u30 30),(R Z7092 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u1 Z211 1),Z4678,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1308 26),(R Z5190 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6211,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3496,Z7288,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z441 65),Z4809,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1815 u100 100),(R Z5444 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,Z6747,Z2645,Z2645⟩,⟨Z3733,Z7602,Z3733,Z3733⟩⟩,⟨⟨Z715,(R (R Z4942 u76 76) u100 100),Z715,Z715⟩,⟨(R u40 Z2039 40),(R Z5668 u100 100),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2879 40),Z6915,(R u40 Z2879 40),(R u40 Z2879 40)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4456 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),Z5095,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2319,Z5861,Z2319,Z2319⟩,⟨(R u63 Z3233 63),Z7143,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4722 u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u94 Z1479 94),(R Z5349 u91 91),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2526 113),Z6447,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3551,(R Z7408 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4844,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1897,Z5484,Z1897,Z1897⟩,⟨(R u113 Z2727 113),Z6790,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3800,Z7755,Z3800,Z3800⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4964 u76 76) u124 124),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2104,(R Z5707 u124 124),Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R Z6957 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4558 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1135,Z5134,Z1135,Z1135⟩,⟨Z2352,Z5991,Z2352,Z2352⟩,⟨(R u63 Z3272 63),Z7192,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4747 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5380 u100 100) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6619,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3596,Z7467,Z3596,Z3596⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4883,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u38 Z1933 38),(R Z5506 u124 124),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2775,Z6846,Z2775,Z2775⟩,⟨Z3876,Z7813,Z3876,Z3876⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5013 u76 76) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2134,(R (R Z5777 u100 100) u124 124),Z2134,Z2134⟩,⟨(R (R Z3015 u90 90) u124 124),Z7026,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4634,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5169,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2375,Z6091,Z2375,Z2375⟩,⟨Z3434,(R Z7214 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u40 Z366 40),Z4784,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5412,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),Z6721,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3690,(R Z7536 u88 88),Z3690,Z3690⟩⟩,⟨⟨Z669,(R Z4901 u124 124),Z669,Z669⟩,⟨Z2016,(R (R Z5630 u91 91) u124 124),Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6891,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z3998 u91 91)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5038 u76 76),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u108 Z2165 108),(R Z5821 u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3124,Z7052,Z3124,Z3124⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4362 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,(R Z5078 u100 100),Z1075,Z1075⟩,⟨(R u108 Z2225 108),Z5847,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3203 u30 30),Z7098,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z226 65),Z4694,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5315,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6231,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3505,(R Z7310 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z450 65),(R Z4826 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1822,Z5450,Z1822,Z1822⟩,⟨Z2664,Z6754,Z2664,Z2664⟩,⟨Z3756,Z7628,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z726 15),(R Z4949 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5683,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z6932 u88 88),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4468 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5099,Z1108,Z1108⟩,⟨Z2329,(R Z5866 u124 124),Z2329,Z2329⟩,⟨(R u63 Z3242 63),Z7150,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z284,(R Z4730 u124 124),Z284,Z284⟩,⟨Z1493,Z5356,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6555,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3569,Z7417,Z3569,Z3569⟩⟩,⟨⟨Z512,Z4848,Z512,Z512⟩,⟨(R Z1919 u102 102),Z5490,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6796 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3854,Z7765,Z3854,Z3854⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4984 u76 76) u91 91),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2109,(R Z5765 u100 100),Z2109,Z2109⟩,⟨Z2965,Z6970,Z2965,Z2965⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4570 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1168,(R Z5149 u100 100),Z1168,Z1168⟩,⟨(R u38 Z2357 38),Z6019,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3320,Z7198,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z334 79),Z4752,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5394,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6663,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3633,Z7488,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z621 15),Z4888,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5594 u91 91),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2792,Z6854,Z2792,Z2792⟩,⟨Z3880,Z7839,Z3880,Z3880⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5017 u76 76) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2144,(R (R Z5781 u100 100) u124 124),Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z7035,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4164⟩⟩,⟨⟨⟨Z159,(R Z4642 u124 124),Z159,Z159⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5176 u124 124),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2381,Z6103,Z2381,Z2381⟩,⟨Z3452,Z7225,Z3452,Z3452⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4791,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1763 u102 102),Z5416,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,Z6730,Z2594,Z2594⟩,⟨Z3696,(R Z7544 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R Z692 u30 30),(R Z4906 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z2025 u104 104),(R Z5640 u91 91),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z6897,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4018⟩,⟨⟨(R (R u84 Z1019 84) u88 88),(R Z5044 u76 76),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u108 Z2174 108),(R Z5826 u124 124),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3151 127),(R Z7068 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4424 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1080,Z5084,Z1080,Z1080⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z5853,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R u94 Z3212 94),Z7106,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z237 65),Z4708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1366 u28 28),Z5323,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6335,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3530,Z7361,Z3530,Z3530⟩⟩,⟨⟨(R u26 Z471 26),(R Z4832 u91 91),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u40 Z1830 40),(R Z5465 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u84 Z2680 84),Z6762,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3763,Z7632,Z3763,Z3763⟩⟩,⟨⟨(R u15 Z734 15),(R Z4954 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z2047 40),Z5695,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u49 Z2920 49),Z6944,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4072 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1119 94),(R Z5119 u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2342,(R Z5871 u124 124),Z2342,Z2342⟩,⟨(R u127 Z3257 127),Z7169,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4736 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5361 u124 124),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2534 113),Z6571,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,Z7444,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z551 79),(R Z4864 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5496,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2745 113),(R Z6804 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3861,Z7774,Z3861,Z3861⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4990 u76 76) u91 91),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2115,(R Z5769 u100 100),Z2115,Z2115⟩,⟨(R u26 Z2978 26),Z6999,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4578 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5153 u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u38 Z2362 38),Z6032,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3328,(R Z7202 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z343 79),(R Z4758 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5399,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6695,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3642,(R Z7500 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z646 79),(R Z4892 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1941 38),(R (R Z5611 u91 91) u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2802 u102 102),Z6881,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3886,Z7852,Z3886,Z3886⟩⟩,⟨⟨(R u84 Z950 84),(R Z5029 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2154,(R Z5785 u100 100),Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R Z7039 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4178⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4656,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1280,(R Z5181 u124 124),Z1280,Z1280⟩,⟨Z2390,Z6155,Z2390,Z2390⟩,⟨Z3460,Z7254,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4797 u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1787,(R Z5435 u91 91),Z1787,Z1787⟩,⟨(R u113 Z2621 113),(R Z6734 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3703,(R Z7562 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R Z696 u30 30),(R Z4916 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R (R Z5645 u91 91) u124 124),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u127 Z2852 127),Z6902,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4032⟩,⟨⟨Z1044,(R Z5048 u76 76),Z1044,Z1044⟩,⟨(R u108 Z2178 108),(R Z5830 u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3163 127),Z7080,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4306 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1053,(R Z5053 u76 76),Z1053,Z1053⟩,⟨(R Z2212 u44 44),(R Z5835 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,(R Z7087 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z199 1),(R Z4668 u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1296 26),Z5187,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2401,Z6195,Z2401,Z2401⟩,⟨Z3489,Z7264,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z434 65),Z4805,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1812 u100 100),(R Z5440 u91 91),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),Z6744,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3716,Z7588,Z3716,Z3716⟩⟩,⟨⟨Z706,(R Z4937 u76 76),Z706,Z706⟩,⟨(R u40 Z2036 40),(R Z5651 u91 91),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2872,Z6909,Z2872,Z2872⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4444 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1089,Z5090,Z1089,Z1089⟩,⟨Z2295,(R Z5858 u124 124),Z2295,Z2295⟩,⟨(R u94 Z3223 94),Z7135,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z261,(R Z4716 u124 124),Z261,Z261⟩,⟨(R Z1470 u30 30),(R Z5345 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),(R Z6393 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3545,(R Z7401 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z503,(R Z4837 u91 91),Z503,Z503⟩,⟨(R u38 Z1873 38),(R Z5472 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2706 49),Z6783,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3793,Z7744,Z3793,Z3793⟩⟩,⟨⟨(R u79 Z748 79),(R Z4961 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z6951 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4504,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z5126 u91 91),Z1129,Z1129⟩,⟨Z2348,Z5967,Z2348,Z2348⟩,⟨(R u63 Z3267 63),Z7186,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z300,(R Z4744 u76 76),Z300,Z300⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5377 u100 100),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2540 113),Z6599,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3593,Z7458,Z3593,Z3593⟩⟩,⟨⟨(R Z586 u28 28),Z4880,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u38 Z1930 38),Z5503,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2769 38),Z6817,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3873,Z7795,Z3873,Z3873⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4999 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2130,(R Z5774 u100 100),Z2130,Z2130⟩,⟨(R Z3012 u124 124),Z7012,(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4586 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,Z5166,Z1186,Z1186⟩,⟨Z2367,Z6071,Z2367,Z2367⟩,⟨Z3378,(R Z7211 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z356,Z4765,Z356,Z356⟩,⟨(R u38 Z1729 38),(R Z5406 u124 124),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2572 113),Z6713,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3651,(R Z7528 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z658 79),Z4898,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1978 40),(R Z5626 u91 91),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2814 63),Z6886,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3986⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5034 u76 76) u124 124),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z2162 u44 44),Z5818,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3095 u28 28) u44 44),Z7049,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4262 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1071,Z5073,Z1071,Z1071⟩,⟨(R u108 Z2219 108),Z5840,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3200 u30 30),(R Z7093 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z213 1),Z4680,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5191,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6219,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3498,Z7290,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z446 65),Z4810,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1817,Z5446,Z1817,Z1817⟩,⟨Z2647,Z6749,Z2647,Z2647⟩,⟨Z3737,Z7604,Z3737,Z3737⟩⟩,⟨⟨(R u94 Z716 94),(R Z4944 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u40 Z2040 40),(R Z5669 u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2886,Z6916,Z2886,Z2886⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4458 u91 91),Z35,Z35⟩,⟨(R Z1101 u30 30),Z5096,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2326,Z5863,Z2326,Z2326⟩,⟨(R u63 Z3235 63),Z7144,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z268,(R Z4724 u124 124),Z268,Z268⟩,⟨(R u94 Z1480 94),(R (R Z5350 u91 91) u124 124),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2527 113),Z6535,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3563,(R Z7409 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4845,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1911,(R Z5486 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z6791,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3817,Z7757,Z3817,Z3817⟩⟩,⟨⟨(R u15 Z759 15),(R Z4965 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2105,(R Z5761 u100 100),Z2105,Z2105⟩,⟨(R u113 Z2956 113),(R Z6958 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4560 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,Z5135,Z1141,Z1141⟩,⟨(R u38 Z2353 38),Z5995,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3317,Z7193,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z320 15),(R Z4748 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5381 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6623,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3613,Z7478,Z3613,Z3613⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4884,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u38 Z1934 38),Z5507,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2781,Z6847,Z2781,Z2781⟩,⟨Z3877,Z7814,Z3877,Z3877⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5014 u76 76) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2135,(R Z5778 u100 100),Z2135,Z2135⟩,⟨(R Z3016 u90 90),Z7032,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4636,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5170 u124 124),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2377,Z6093,Z2377,Z2377⟩,⟨Z3437,Z7217,Z3437,Z3437⟩⟩,⟨⟨(R u40 Z369 40),(R Z4786 u91 91),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5413 u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2576 113),Z6727,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3691,(R Z7537 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z671,Z4902,Z671,Z671⟩,⟨Z2019,(R Z5631 u91 91),Z2019,Z2019⟩,⟨(R u127 Z2837 127),Z6892,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4002⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R Z5039 u76 76),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u108 Z2166 108),Z5822,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3127 63),Z7055,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4274 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4364 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5080,Z1076,Z1076⟩,⟨Z2229,Z5849,Z2229,Z2229⟩,⟨Z3209,Z7101,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z227 65),Z4696,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1362 u28 28),(R Z5317 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3506,(R Z7318 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4828 u91 91) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u40 Z1824 40),Z5451,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2668,Z6755,Z2668,Z2668⟩,⟨Z3758,Z7629,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4950 u76 76) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5685 u124 124),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z6936,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4474 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1110 94),(R Z5100 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2330,Z5867,Z2330,Z2330⟩,⟨(R u63 Z3247 63),Z7151,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z285,(R Z4732 u124 124),Z285,Z285⟩,⟨(R Z1499 u95 95),Z5357,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2531 113),Z6559,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3570,Z7419,Z3570,Z3570⟩⟩,⟨⟨(R u15 Z518 15),(R Z4860 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1920 u102 102),Z5491,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6797 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3858,Z7766,Z3858,Z3858⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4987 u76 76) u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2110,(R (R Z5766 u100 100) u124 124),Z2110,Z2110⟩,⟨Z2968,Z6993,Z2968,Z2968⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4572 u100 100),Z87,Z87⟩,⟨Z1171,(R Z5150 u100 100),Z1171,Z1171⟩,⟨Z2358,Z6023,Z2358,Z2358⟩,⟨Z3324,Z7199,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z335 79),Z4753,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5395 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6667,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3637,(R Z7491 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z622 15),Z4889,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R Z5596 u91 91) u124 124),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2794,Z6855,Z2794,Z2794⟩,⟨Z3881,Z7842,Z3881,Z3881⟩⟩,⟨⟨Z917,(R (R Z5018 u76 76) u100 100),Z917,Z917⟩,⟨Z2145,(R Z5782 u100 100),Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z7036,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4172⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4644 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1235,Z5177,Z1235,Z1235⟩,⟨Z2384,Z6131,Z2384,Z2384⟩,⟨Z3454,Z7226,Z3454,Z3454⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4792,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1770,(R Z5417 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6731,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3697,(R Z7545 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z693,(R (R Z4911 u76 76) u100 100),Z693,Z693⟩,⟨(R Z2027 u104 104),(R (R Z5641 u91 91) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),Z6898,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4020⟩,⟨⟨Z1023,(R (R Z5045 u76 76) u124 124),Z1023,Z1023⟩,⟨(R u108 Z2175 108),Z5827,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3152 127),Z7069,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4430 u91 91) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z5085,Z1082,Z1082⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5854,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u94 Z3213 94),Z7128,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z238 65),Z4709,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,(R Z5325 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6343,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3531,Z7394,Z3531,Z3531⟩⟩,⟨⟨Z472,(R Z4833 u91 91),Z472,Z472⟩,⟨(R u40 Z1831 40),(R Z5466 u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u84 Z2686 84),Z6763,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3764,Z7738,Z3764,Z3764⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4956 u76 76) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z2048 40),Z5698,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u49 Z2932 49),Z6945,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4492,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1120 94),(R Z5120 u91 91),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2343,(R Z5872 u124 124),Z2343,Z2343⟩,⟨(R u127 Z3260 127),Z7170,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4738 u76 76) u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u94 Z1535 94),Z5362,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2535 113),Z6579,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3578,Z7445,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z556 79),(R Z4865 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5497 u124 124),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2753,(R Z6805 u88 88),Z2753,Z2753⟩,⟨Z3863,Z7784,Z3863,Z3863⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4992 u76 76) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2116,(R Z5770 u100 100),Z2116,Z2116⟩,⟨(R u26 Z2981 26),Z7000,(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4580 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5154 u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u38 Z2363 38),Z6035,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3351,(R Z7205 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z344 79),Z4760,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5400,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),Z6699,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3644,(R Z7522 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z647 79),Z4893,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1942 38),(R (R Z5613 u91 91) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2803 u102 102),Z6882,(R Z2803 u102 102),(R Z2803 u102 102)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z969 u91 91),(R Z5030 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2155,(R (R Z5786 u100 100) u124 124),Z2155,Z2155⟩,⟨(R (R Z3068 u91 91) u124 124),Z7043,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,Z4180⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4658,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5182,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2395 u102 102),Z6159,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3462,Z7255,Z3462,Z3462⟩⟩,⟨⟨Z406,Z4798,Z406,Z406⟩,⟨Z1788,(R Z5436 u91 91),Z1788,Z1788⟩,⟨(R u113 Z2622 113),Z6735,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3704,(R Z7563 u88 88),Z3704,Z3704⟩⟩,⟨⟨(R Z697 u30 30),(R Z4917 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5647 u91 91),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2855,(R Z6903 u88 88),Z2855,Z2855⟩,Z4034⟩,⟨⟨Z1046,(R (R Z5049 u76 76) u124 124),Z1046,Z1046⟩,⟨Z2179,Z5831,Z2179,Z2179⟩,⟨(R u127 Z3164 127),Z7081,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4308 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4324,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1057,(R (R Z5054 u76 76) u124 124),Z1057,Z1057⟩,⟨(R Z2214 u44 44),Z5836,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3185,(R Z7089 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u1 Z200 1),Z4672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1297 26),(R Z5188 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6199,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3491,Z7271,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z437 65),Z4806,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1813 u100 100),(R (R Z5441 u91 91) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),Z6745,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3719,Z7594,Z3719,Z3719⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4939 u76 76) u91 91),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u40 Z2037 40),(R (R Z5652 u91 91) u124 124),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2875 40),Z6911,(R u40 Z2875 40),(R u40 Z2875 40)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4448 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1092,(R Z5092 u100 100),Z1092,Z1092⟩,⟨Z2300,Z5859,Z2300,Z2300⟩,⟨(R Z3224 u128 128),Z7136,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u38 Z262 38),Z4718,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1471 u30 30),(R Z5346 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),(R Z6395 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,(R Z7402 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4839 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1885,Z5481,Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6784,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3794,Z7746,Z3794,Z3794⟩⟩,⟨⟨(R u79 Z750 79),(R Z4962 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,(R Z5705 u124 124),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z6955 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4508 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1130,(R Z5128 u100 100),Z1130,Z1130⟩,⟨(R u38 Z2350 38),Z5971,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3269 63),(R Z7188 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4745 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5378 u100 100),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2541,Z6607,Z2541,Z2541⟩,⟨Z3594,Z7459,Z3594,Z3594⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4881 u124 124),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u38 Z1931 38),(R Z5504 u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2770 38),Z6839,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3874,Z7796,Z3874,Z3874⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5000 u76 76) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2131,(R Z5775 u100 100),Z2131,Z2131⟩,⟨(R (R Z3013 u90 90) u124 124),Z7014,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z4140 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4587 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,Z5167,Z1192,Z1192⟩,⟨(R u38 Z2368 38),Z6079,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3432,(R Z7212 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z359,(R Z4766 u124 124),Z359,Z359⟩,⟨(R u38 Z1730 38),(R Z5410 u124 124),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2573 113),Z6714,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3665,(R Z7529 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z659 79),(R Z4899 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1990,(R Z5628 u91 91),Z1990,Z1990⟩,⟨(R u63 Z2815 63),(R Z6887 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3988⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z5035 u76 76),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u108 Z2163 108),Z5819,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7050,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4264 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4354,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,(R Z5075 u91 91),Z1072,Z1072⟩,⟨(R u108 Z2223 108),Z5843,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3201 u30 30),(R Z7094 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z221 65),Z4684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R Z5192 u124 124),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6223,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3500,Z7291,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z447 65),(R Z4811 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u40 Z1819 40),Z5447,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2652,(R Z6750 u88 88),Z2652,Z2652⟩,⟨Z3739,Z7611,Z3739,Z3739⟩⟩,⟨⟨(R u94 Z717 94),(R Z4945 u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R (R Z5670 u100 100) u124 124),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R (R Z2906 u104 104) u128 128),Z6930,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4460 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),Z5097,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2327,(R Z5864 u124 124),Z2327,Z2327⟩,⟨(R u63 Z3237 63),Z7146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z275,Z4726,Z275,Z275⟩,⟨(R u94 Z1481 94),(R Z5351 u91 91),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3564,(R Z7410 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R Z510 u90 90),Z4846,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1912,Z5487,Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z6792,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3823,Z7758,Z3823,Z3823⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4981 u76 76) u91 91) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2107,(R Z5763 u100 100),Z2107,Z2107⟩,⟨(R u113 Z2958 113),Z6967,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4562 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1153,(R Z5136 u124 124),Z1153,Z1153⟩,⟨Z2354,Z6007,Z2354,Z2354⟩,⟨Z3318,Z7194,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4749 u76 76) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1659,Z5390,Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6627,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3620,Z7485,Z3620,Z3620⟩⟩,⟨⟨Z618,Z4886,Z618,Z618⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5508 u124 124),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2783,Z6850,Z2783,Z2783⟩,⟨Z3878,Z7817,Z3878,Z3878⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5015 u76 76) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2136,(R Z5779 u100 100),Z2136,Z2136⟩,⟨(R (R Z3017 u90 90) u124 124),Z7033,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,Z4158⟩⟩,⟨⟨⟨Z141,Z4638,Z141,Z141⟩,⟨(R Z1205 u20 20),Z5171,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2378,Z6095,Z2378,Z2378⟩,⟨Z3439,Z7218,Z3439,Z3439⟩⟩,⟨⟨(R u40 Z372 40),Z4787,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5414,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2577 113),Z6728,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3692,(R Z7538 u88 88),Z3692,Z3692⟩⟩,⟨⟨Z680,(R Z4903 u124 124),Z680,Z680⟩,⟨Z2022,(R Z5635 u91 91),Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z6893,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4004⟩,⟨⟨(R u84 Z1012 84),(R (R Z5040 u76 76) u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2169,Z5823,Z2169,Z2169⟩,⟨(R u63 Z3128 63),Z7066,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4366,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z5081,Z1077,Z1077⟩,⟨Z2241,(R Z5850 u124 124),Z2241,Z2241⟩,⟨(R u94 Z3210 94),Z7104,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z232 65),Z4698,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1363 u28 28),Z5319,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,Z6279,Z2454,Z2454⟩,⟨Z3517,(R Z7319 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z455,(R Z4830 u91 91),Z455,Z455⟩,⟨(R u40 Z1825 40),(R Z5452 u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2670 u20 20),Z6760,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3759,Z7630,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z730 15),(R Z4951 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5686,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z6937,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4476 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1111 94),Z5101,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2338,(R Z5869 u124 124),Z2338,Z2338⟩,⟨(R u127 Z3253 127),Z7161,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z287,(R Z4733 u76 76),Z287,Z287⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5359,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2532 113),Z6563,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3572,Z7421,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z519 15),(R Z4861 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1922 u102 102),(R Z5492 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6802 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3859,Z7767,Z3859,Z3859⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4988 u76 76) u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2112,(R Z5767 u100 100),Z2112,Z2112⟩,⟨(R u26 Z2969 26),Z6995,(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4574 u100 100),Z88,Z88⟩,⟨Z1174,(R Z5151 u100 100),Z1174,Z1174⟩,⟨Z2360,Z6027,Z2360,Z2360⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z340 79),(R Z4755 u91 91),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5396,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6671,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3639,(R Z7498 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z634 15),Z4890,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z5609 u91 91) u100 100),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R Z2800 u102 102),Z6862,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3882,Z7849,Z3882,Z3882⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5019 u76 76) u100 100) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2146,(R Z5783 u100 100),Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z7037,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4174⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4646,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1236 26),Z5179,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2386,Z6139,Z2386,Z2386⟩,⟨Z3456,Z7248,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4795,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1783,(R Z5431 u91 91),Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z6732,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3699,(R Z7555 u88 88),Z3699,Z3699⟩⟩,⟨⟨(R Z694 u30 30),(R Z4913 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2028 u104 104),(R Z5642 u91 91),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),Z6899,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4022⟩,⟨⟨Z1025,(R Z5046 u76 76),Z1025,Z1025⟩,⟨(R u108 Z2176 108),Z5828,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3153 127),Z7072,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4432 u91 91) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1083,(R Z5086 u124 124),Z1083,Z1083⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z5855 u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3220,Z7129,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z239 65),Z4710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1467,Z5326,Z1467,Z1467⟩,⟨(R u49 Z2511 49),(R Z6363 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3539,Z7395,Z3539,Z3539⟩⟩,⟨⟨(R u26 Z475 26),(R Z4834 u91 91),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1834,(R Z5469 u100 100),Z1834,Z1834⟩,⟨(R (R Z2694 u100 100) u124 124),Z6771,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3765,Z7739,Z3765,Z3765⟩⟩,⟨⟨(R u15 Z737 15),(R Z4958 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z2049 40),(R Z5700 u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2940 113),(R Z6946 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4082 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4498,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R Z5123 u91 91),Z1121,Z1121⟩,⟨Z2344,Z5955,Z2344,Z2344⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7171,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4739 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u94 Z1536 94),(R Z5374 u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z6587,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3579,Z7450,Z3579,Z3579⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z4866 u100 100) u124 124),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5498,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u38 Z2761 38),Z6808,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3864,Z7792,Z3864,Z3864⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4994 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R Z5771 u100 100),Z2121,Z2121⟩,⟨(R u26 Z2984 26),Z7007,(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4582 u100 100) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5155 u100 100) u124 124),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2364,(R Z6047 u88 88),Z2364,Z2364⟩,⟨Z3352,(R Z7206 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z346 79),Z4761,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5401 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6703,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3645,(R Z7523 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z648 79),Z4894,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1943 38),(R (R Z5614 u91 91) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2804 u102 102),Z6883,(R Z2804 u102 102),(R Z2804 u102 102)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5031 u76 76),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2156,(R Z5787 u100 100),Z2156,Z2156⟩,⟨(R Z3092 u44 44),Z7044,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4660,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1283 u90 90) u91 91),Z5183,(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R Z2398 u102 102),Z6163,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3463,Z7256,Z3463,Z3463⟩⟩,⟨⟨(R u1 Z414 1),(R Z4800 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1789,(R Z5437 u91 91),Z1789,Z1789⟩,⟨(R u113 Z2623 113),Z6738,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3706,(R Z7564 u88 88),Z3706,Z3706⟩⟩,⟨⟨Z702,(R Z4918 u76 76),Z702,Z702⟩,⟨(R u40 (R u38 Z2033 38) 40),(R (R Z5648 u91 91) u124 124),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2859,Z6904,Z2859,Z2859⟩,Z4036⟩,⟨⟨Z1048,(R Z5050 u76 76),Z1048,Z1048⟩,⟨Z2180,Z5832,Z2180,Z2180⟩,⟨(R u127 Z3165 127),(R Z7082 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4332 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1063,(R Z5055 u76 76),Z1063,Z1063⟩,⟨(R u108 Z2217 108),(R Z5837 u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3198,(R Z7091 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z201 1),Z4676,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1298 26),Z5189,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6203,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3495,Z7281,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z440 65),Z4808,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1814 u100 100),(R Z5442 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z6746,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3722,Z7596,Z3722,Z3722⟩⟩,⟨⟨(R u94 Z714 94),(R Z4940 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u40 Z2038 40),(R Z5665 u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2878 40),Z6914,(R u40 Z2878 40),(R u40 Z2878 40)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4454 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5094,Z1095,Z1095⟩,⟨Z2313,(R Z5860 u124 124),Z2313,Z2313⟩,⟨(R u63 Z3232 63),Z7142,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u38 Z263 38),Z4720,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u94 Z1478 94),(R Z5348 u91 91),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2525 113),Z6411,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3550,(R Z7407 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R Z507 u76 76),Z4842,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1886,Z5483,Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z6785,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3799,Z7747,Z3799,Z3799⟩⟩,⟨⟨(R u79 Z751 79),(R Z4963 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2096,Z5706,Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z6956 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1132,Z5130,Z1132,Z1132⟩,⟨Z2351,(R Z5975 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3270 63),Z7189,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4746 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5379 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3595,Z7466,Z3595,Z3595⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4882,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u38 Z1932 38),Z5505,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2773 38),Z6845,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3875,Z7807,Z3875,Z3875⟩⟩,⟨⟨Z864,(R Z5001 u76 76),Z864,Z864⟩,⟨Z2133,(R Z5776 u100 100),Z2133,Z2133⟩,⟨(R (R Z3014 u90 90) u124 124),Z7015,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4588 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1198,Z5168,Z1198,Z1198⟩,⟨Z2371,Z6087,Z2371,Z2371⟩,⟨Z3433,(R Z7213 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z365,Z4767,Z365,Z365⟩,⟨Z1736,Z5411,Z1736,Z1736⟩,⟨(R u113 Z2574 113),(R Z6717 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3689,(R Z7530 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z660 79),Z4900,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2015,(R Z5629 u91 91),Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6888,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3992⟩,⟨⟨(R u84 Z1006 84),(R Z5036 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 Z2164 108),Z5820,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7051,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4356,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1074,Z5076,Z1074,Z1074⟩,⟨(R u108 Z2224 108),Z5844,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3202 u30 30),Z7097,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u65 Z225 65),Z4692,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5314 u91 91),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6227,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3501,Z7292,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z449 65),Z4812,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1821,Z5448,Z1821,Z1821⟩,⟨Z2658,Z6751,Z2658,Z2658⟩,⟨Z3746,Z7622,Z3746,Z3746⟩⟩,⟨⟨(R Z719 u80 80),(R Z4948 u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5671 u100 100),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6931,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4464 u91 91) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1107 94),Z5098,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2328,Z5865,Z2328,Z2328⟩,⟨(R u63 Z3239 63),Z7148,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z276,Z4728,Z276,Z276⟩,⟨(R u94 Z1482 94),(R Z5353 u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3566,Z7415,Z3566,Z3566⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4847 u124 124),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1918 u102 102),Z5489,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2733 113),(R Z6793 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3830,Z7764,Z3830,Z3830⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4983 u76 76) u91 91),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2108,(R Z5764 u100 100),Z2108,Z2108⟩,⟨Z2961,Z6969,Z2961,Z2961⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4564 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨(R u38 Z2356 38),Z6015,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3319,Z7196,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z331 79),(R Z4750 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5393,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6659,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3632,Z7486,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z619 15),(R Z4887 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5590 u91 91),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2790,Z6853,Z2790,Z2790⟩,⟨Z3879,Z7838,Z3879,Z3879⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5016 u76 76) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2142,(R Z5780 u100 100),Z2142,Z2142⟩,⟨Z3018,Z7034,Z3018,Z3018⟩,Z4160⟩⟩,⟨⟨⟨Z146,Z4640,Z146,Z146⟩,⟨(R (R Z1207 u20 20) u32 32),Z5175,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2380,Z6099,Z2380,Z2380⟩,⟨Z3451,Z7224,Z3451,Z3451⟩⟩,⟨⟨Z380,(R Z4789 u100 100),Z380,Z380⟩,⟨(R Z1762 u100 100),(R Z5415 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2593,Z6729,Z2593,Z2593⟩,⟨Z3694,(R Z7542 u88 88),Z3694,Z3694⟩⟩,⟨⟨Z689,(R Z4905 u76 76),Z689,Z689⟩,⟨(R Z2024 u104 104),(R Z5639 u91 91),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6895,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4010 u100 100)⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R Z5041 u76 76),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u108 Z2173 108),Z5824,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3140 63),Z7067,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4368,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,Z5082,Z1079,Z1079⟩,⟨(R u108 Z2269 108),Z5851,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3211,Z7105,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z233 65),Z4700,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1364 u28 28),Z5320,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2477 u44 44),Z6311,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3525,Z7331,Z3525,Z3525⟩⟩,⟨⟨Z459,(R Z4831 u91 91),Z459,Z459⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨(R Z2673 u20 20),Z6761,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3760,Z7631,Z3760,Z3760⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4953 u76 76) u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5690,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2912,Z6943,Z2912,Z2912⟩,(R (R Z4070 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4484,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R (R Z5117 u91 91) u100 100),Z1112,Z1112⟩,⟨Z2341,Z5870,Z2341,Z2341⟩,⟨(R u127 Z3254 127),Z7168,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z294,(R Z4735 u76 76),Z294,Z294⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5360,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2533 113),Z6567,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3574,Z7422,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z531 15),(R Z4863 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1923,Z5493,Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6803 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3860,Z7768,Z3860,Z3860⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4989 u76 76) u91 91) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2113,(R Z5768 u100 100),Z2113,Z2113⟩,⟨Z2977,Z6997,Z2977,Z2977⟩,(R (R Z4114 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4576 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5152 u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2361,Z6031,Z2361,Z2361⟩,⟨Z3327,Z7201,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z341 79),Z4756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5398,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z6691,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3641,(R Z7499 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z645 79),Z4891,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z5610 u91 91) u100 100),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2801,Z6871,Z2801,Z2801⟩,⟨Z3883,Z7851,Z3883,Z3883⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z5020 u76 76) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2153,(R (R Z5784 u100 100) u124 124),Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z7038,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4176⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4648,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1241 26),Z5180,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2387,Z6147,Z2387,Z2387⟩,⟨Z3458,Z7249,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4796,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1786,(R (R Z5433 u91 91) u100 100),Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6733,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3701,(R Z7556 u88 88),Z3701,Z3701⟩⟩,⟨⟨(R Z695 u30 30),(R Z4914 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2029,(R Z5643 u91 91),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6900,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4024⟩,⟨⟨Z1039,(R Z5047 u76 76),Z1039,Z1039⟩,⟨(R u108 Z2177 108),Z5829,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3162 127),Z7079,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4440 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,Z5087,Z1086,Z1086⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z5856,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R u94 Z3221 94),Z7133,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z244,Z4712,Z244,Z244⟩,⟨(R Z1468 u30 30),(R (R Z5342 u91 91) u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2512 49),(R Z6387 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3540,Z7397,Z3540,Z3540⟩⟩,⟨⟨(R u26 Z478 26),(R Z4835 u91 91),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u40 Z1837 40),(R Z5470 u100 100),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2700,Z6778,Z2700,Z2700⟩,⟨Z3767,Z7740,Z3767,Z3767⟩⟩,⟨⟨(R u15 Z741 15),(R Z4959 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z2050 40),Z5702,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2943 113),(R Z6949 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1122 94),(R Z5124 u91 91),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z7172,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4741 u76 76) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5375 u100 100),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2537 113),Z6591,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3589,Z7451,Z3589,Z3589⟩⟩,⟨⟨Z567,(R Z4867 u100 100),Z567,Z567⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5501 u124 124),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u38 Z2767 38),Z6809,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3866,Z7793,Z3866,Z3866⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4995 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2122,(R (R Z5772 u100 100) u124 124),Z2122,Z2122⟩,⟨Z2997,Z7008,Z2997,Z2997⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4584 u100 100) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1181 u95 95),(R Z5156 u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u38 Z2365 38),Z6063,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3357,(R Z7207 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z349,Z4762,Z349,Z349⟩,⟨Z1712,Z5402,Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z6707,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3647,(R Z7525 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z656 79),Z4895,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1944 38),(R (R (R Z5615 u91 91) u100 100) u124 124),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2805 u102 102),Z6884,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3978⟩,⟨⟨(R u84 Z999 84),(R Z5032 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2157 u44 44),(R (R Z5788 u100 100) u124 124),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3093 u28 28),Z7045,(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4188⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4664,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1285 u90 90) u91 91),Z5184,(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R Z2399 u102 102),Z6165,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3465,Z7262,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z415 1),Z4801,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1808,(R Z5438 u91 91),Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6739,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3708,(R Z7565 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4919 u76 76) u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5649 u91 91),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2860,Z6907,Z2860,Z2860⟩,Z4038⟩,⟨⟨Z1051,(R Z5051 u76 76),Z1051,Z1051⟩,⟨Z2187,(R Z5833 u124 124),Z2187,Z2187⟩,⟨(R u127 Z3166 127),(R Z7085 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31998 ok31998)
