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
private def s23982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006115321614434320) (lf 57349) (lf 57349)) (node (lf 61026184060971) (lf 1004410478438940684) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510330785941) (lf 9002776794681489833992) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224653533) (lf 8560172049193664806954) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745239183) (lf 837765192095219752) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 122606687223846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890928797) (lf 666609716033650700) (lf 123709890928797) (lf 123709890928797)) (node (lf 3424537) (lf 7748479285549995622450) (lf 3424537) (lf 3424537))) (node (node (lf 6107389979) (lf 8265105211006091182126) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 1099000916973879352) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 747678905225494548) (lf 16175145191) (lf 16175145191)) (node (lf 3211601) (lf 7453376426261984362564) (lf 3211601) (lf 3211601))) (node (node (lf 270365) (lf 8855446074954330406990) (lf 270365) (lf 270365)) (node (lf 100949364644900102929465358) (lf 115455096930384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 909808493958610964) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080971122617221136))) (node (node (node (lf 1409359877) (lf 8855419019271705673744) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 1062972117002059788) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917328870719638) (lf 8117369107938839773192) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 990889780730806320) (lf 2105595) (lf 2105595))) (node (node (lf 82209907429036952849072136) (lf 864793387331960872) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9224227824150620029098) (lf 1004423674591936554) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 8707628891700623392780) (lf 1827023) (lf 1827023)) (node (lf 3506473) (lf 7748479288848530505784) (lf 3506473) (lf 3506473))) (node (node (lf 51129237020685) (lf 8265123229802647207990) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430036103) (lf 1004411581708681284) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 8707628896098669903892) (lf 1941613) (lf 1941613)) (node (lf 3244381) (lf 9003002007648207601732) (lf 3244381) (lf 3244381))) (node (node (lf 1008911880453062800) (lf 8855446081551400173658) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7584096337) (lf 1098993765584724050) (lf 7584096337) (lf 7584096337)) (node (lf 2007253) (lf 9003074038853966594068) (lf 2007253) (lf 2007253)) (lf 878307492936286266))) (node (node (node (lf 13356032135) (lf 7822203199355556839452) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322962) (lf 1004410478975811604) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139083) (lf 9002857859474782650376) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 1044938474622779440) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161191059) (lf 1080977167783411752) (lf 14161191059) (lf 14161191059)) (node (lf 1581245) (lf 120959097602096) (lf 1581245) (lf 1581245)) (node (lf 1892547) (lf 7453313345080875483148) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 990893079265935416) (lf 3424567) (lf 3424567))) (node (node (lf 121506572181645) (lf 9298167921729048674362) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206509461643) (lf 1062972120760156228) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 801722102901522452) (lf 16040943823) (lf 16040943823)) (node (lf 3260777) (lf 1062977062656868432) (lf 3260777) (lf 3260777))) (node (node (lf 31339370061863) (lf 882810539452432392) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361377491) (lf 6936606350433440595976) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248886969) (lf 8707691956389057855526) (lf 17248886969) (lf 17248886969)) (lf 1080981571400237142))) (node (node (node (lf 13624500363) (lf 8043708243428550230044) (lf 13624500363) (lf 13624500363)) (node (lf 16443220117) (lf 1098983322371915796) (lf 16443220117) (lf 16443220117)) (node (lf 6510321749) (lf 8707809033486695284744) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 1062960569982206000) (lf 3187075) (lf 3187075))) (node (node (lf 712727) (lf 6863008546213539004462) (lf 712727) (lf 712727)) (node (lf 1564855) (lf 1004411580500721714) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 7453376395475658784780) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 8707746011679214305340) (lf 3178821) (lf 3178821))) (node (node (lf 1319067) (lf 9298140903429819285568) (lf 1319067) (lf 1319067)) (node (lf 7315480589) (lf 1098987168514957382) (lf 7315480589) (lf 7315480589)) (node (lf 1153054011731837160) (lf 7305757411287486660628) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3252619)) (node (node (lf 15772016811) (lf 666609717040283660) (lf 15772016811) (lf 15772016811)) (node (lf 51132995624981) (lf 8707529810309797806088) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 8707854085975643488294) (lf 16846250203) (lf 16846250203)) (lf 927820693310341136)))) (node (node (node (node (lf 548869) (lf 7896134284241535614992) (lf 548869) (lf 548869)) (node (lf 131403384971431) (lf 909804096918732812) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 882780298319101960) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513900345131228) (lf 945849385739747370) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745222791) (lf 963865983540641832) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 1062972118746890278) (lf 3825655849) (lf 3825655849)) (node (lf 1008927827197329564) (lf 9002677717688710758412) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473693) (lf 8560172053591711318066) (lf 3473693) (lf 3473693))) (node (node (lf 14698127515) (lf 8855446057362144362542) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 1004411581171810364) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 747678907372978196) (lf 7315742795) (lf 7315742795)) (node (lf 3277139) (lf 8117477227315245695044) (lf 3277139) (lf 3277139))) (node (node (lf 270353) (lf 8265105231896812109908) (lf 270353) (lf 270353)) (node (lf 131405532717199) (lf 127550328922192) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407238955417684) (lf 945837291111841812) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 107214061027368))) (node (node (node (lf 4630683653) (lf 837755296490520604) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 860278798225293332) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 6936804508817045258248) (lf 6510272597) (lf 6510272597)) (node (lf 2105535) (lf 882806686598234160) (lf 2105535) (lf 2105535))) (node (node (lf 720655664502898824) (lf 1135009369000722472) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1548349) (lf 105015306240048) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 882782497342357516) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260715) (lf 9002857885863061717048) (lf 3260715) (lf 3260715))) (node (node (lf 85837127537679366701088780) (lf 7896071256936496496698) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13356277897) (lf 107764957970500) (lf 13356277897) (lf 13356277897)) (node (lf 16175177963) (lf 846758097833033748) (lf 16175177963) (lf 16175177963)) (node (lf 3440993) (lf 8707773038774536716358) (lf 3440993) (lf 3440993))) (node (node (lf 1368103) (lf 105013293342740) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078771728) (lf 1062972122370768988) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023655) (lf 882796790993518630) (lf 2023655) (lf 2023655)) (lf 954870336271843392))) (node (node (node (lf 9740061023700435124228) (lf 7084387479601361141788) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1548467) (lf 1004413777510744084) (lf 1548467) (lf 1548467)) (node (lf 9224371956933029675162) (lf 8117450172732132589576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 909834881834975280) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161240211) (lf 1080980466318344232) (lf 14161240211) (lf 14161240211)) (node (lf 16980123837) (lf 129755190755376) (lf 16980123837) (lf 16980123837)) (node (lf 133056612319426) (lf 7305757406889440149516) (lf 133056612319426) (lf 133056612319426)) (node (lf 3178813) (lf 8117513249515194957880) (lf 3178813) (lf 3178813))) (node (node (lf 8117414157133615939732) (lf 8043708263219759530048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053955576127045770) (lf 909835982755938374) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 9002812830075578630164) (lf 16040714415) (lf 16040714415)) (node (lf 3285391) (lf 9003074072938827055186) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241161) (lf 909801897895477256) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 630578719991365640) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 135256306679992) (lf 8560136018197622521894) (lf 135256306679992) (lf 135256306679992)) (lf 1135030264486920288))) (node (node (node (lf 9887580933094851559428) (lf 8855392004271011168284) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 105014500917286) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 9003001974662858768392) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 127550328799280) (lf 3482023) (lf 3482023))) (node (node (lf 12282159239) (lf 9297996778346138517550) (lf 12282159239) (lf 12282159239)) (node (lf 96716463925156082222497824) (lf 1062972119552196658) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911015) (lf 8117477196528920117260) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 7748542341442337062972) (lf 3342661) (lf 3342661))) (node (node (lf 1826977) (lf 7896161339924160348238) (lf 1826977) (lf 1826977)) (node (lf 7315628113) (lf 945866978798223434) (lf 7315628113) (lf 7315628113)) (node (lf 140753663541480) (lf 8117414150532183326740) (lf 140753663541480) (lf 140753663541480)) (lf 3375485)) (node (node (lf 1548459) (lf 860280996711710732) (lf 1548459) (lf 1548459)) (node (lf 6241820741) (lf 7231871349203642138632) (lf 6241820741) (lf 6241820741)) (node (lf 70926889558125) (lf 828755793683021866) (lf 70926889558125) (lf 70926889558125)) (lf 1008885487810969616)))) (node (node (node (node (lf 1138823) (lf 9298086833846011674640) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 945832893937762316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 990866690986606600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9335178535360133824700) (lf 1098971775352045610) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26939175854093) (lf 1135002771930857512) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953526455) (lf 860285396771553322) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 7231871351402665394188) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 1044932977064804402) (lf 3440927) (lf 3440927))) (node (node (lf 14698111115) (lf 7896071254737473241142) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504854511682) (lf 1004423675799896124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 765693303735009300) (lf 16846266603) (lf 16846266603)) (node (lf 3211609) (lf 990899676335702084) (lf 3211609) (lf 3211609))) (node (node (lf 6509830161) (lf 9298167936022699835476) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998018190) (lf 134148203995216) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549875) (lf 1098959680724140052) (lf 16980549875) (lf 16980549875)) (lf 131954482479144))) (node (node (node (lf 4765048839) (lf 963856087935942684) (lf 4765048839) (lf 4765048839)) (node (lf 12550856883) (lf 105013292957716) (lf 12550856883) (lf 12550856883)) (node (lf 189122443133012) (lf 7231970428395444469768) (lf 189122443133012) (lf 189122443133012)) (node (lf 2056383) (lf 1044936275599491120) (lf 2056383) (lf 2056383))) (node (node (lf 87970662154376) (lf 981890277923356712) (lf 87970662154376) (lf 87970662154376)) (node (lf 68723839311901) (lf 107758515421232) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668512) (lf 945832893065068556) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211569) (lf 8117450199120411656248) (lf 3211569) (lf 3211569))) (node (node (lf 85837127663781805736230924) (lf 8265069188806141919290) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13289160840) (lf 1004418178778546244) (lf 13289160840) (lf 13289160840)) (node (lf 1957999) (lf 81369229557780) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 1044946171204337738) (lf 3539297) (lf 3539297))) (node (node (lf 127005875364007) (lf 129755190755423) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 1062977070374420584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 7231925408891845099558) (lf 16577880247) (lf 16577880247)) (lf 1080971125838446656))) (node (node (node (lf 2885787659) (lf 9297996768450533867548) (lf 2885787659) (lf 2885787659)) (node (lf 1548473) (lf 1004418175557320724) (lf 1548473) (lf 1548473)) (node (lf 53332555817045) (lf 9002902895471056437256) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050849) (lf 1062957271447273520) (lf 17249050849) (lf 17249050849))) (node (node (lf 5704491029) (lf 1080981565829988392) (lf 5704491029) (lf 5704491029)) (node (lf 16980091037) (lf 134155384815664) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 7305793435686459179020) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8707908139066776682552) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 7896161332227578953792) (lf 270363) (lf 270363)) (node (lf 6241787979) (lf 122608834707526) (lf 6241787979) (lf 6241787979)) (node (lf 62129722695729) (lf 7453313349478921994260) (lf 62129722695729) (lf 62129722695729)) (lf 3506545)) (node (node (lf 10920724719606218145800) (lf 945830694914506760) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8929206034056095482002) (lf 9002641686692668473352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 8707745999584586399782) (lf 8389615675) (lf 8389615675)) (lf 7600761199080276983824))) (node (node (node (lf 10537279629) (lf 8855401011470265925660) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407757334) (lf 860288695038050342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 105181121531399715726983196) (lf 6124985642184786214924) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3375377) (lf 1062970465587003440) (lf 3375377) (lf 3375377))) (node (node (lf 172041) (lf 8265006131814288850990) (lf 172041) (lf 172041)) (node (lf 869299194305118368) (lf 882806688410271800) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266164902) (lf 1044912086343876620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 1044938474622943292) (lf 3260743) (lf 3260743))) (node (node (lf 1826971) (lf 9298113889528636407886) (lf 1826971) (lf 1826971)) (node (lf 6241689613) (lf 1044946171204460618) (lf 6241689613) (lf 6241689613)) (node (lf 7852679219) (lf 7453367392674450538516) (lf 7852679219) (lf 7852679219)) (lf 3506557)) (node (node (lf 1548429) (lf 801717705861644300) (lf 1548429) (lf 1548429)) (node (lf 5704818709) (lf 765686706665242632) (lf 5704818709) (lf 5704818709)) (node (lf 68726792364093) (lf 990885382684278826) (lf 68726792364093) (lf 68726792364093)) (lf 7084333429808762830864)))) (node (node (node (node (lf 1597579) (lf 8265105194513416765456) (lf 1597579) (lf 1597579)) (node (lf 35737416622097) (lf 1044912086343999500) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839151175) (lf 7231925392399170682888) (lf 5839151175) (lf 5839151175)) (node (lf 1056863) (lf 846774590507466800) (lf 1056863) (lf 1056863))) (node (node (lf 44533509398541) (lf 954863182198259752) (lf 44533509398541) (lf 44533509398541)) (node (lf 67623924949035) (lf 882798991828877354) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 8707610877302113878028) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 9003074055346641010738) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 8043708257722201391158) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430101703) (lf 1098983325056270396) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 7453250299084138692628) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 8117513256112264724548) (lf 3391835) (lf 3391835))) (node (node (lf 15100813469) (lf 9298140915524447191126) (lf 15100813469) (lf 15100813469)) (node (lf 5436465169) (lf 1044950569250971730) (lf 5436465169) (lf 5436465169)) (node (lf 16980549875) (lf 8707854076080038838292) (lf 16980549875) (lf 16980549875)) (lf 1080971124630487086))) (node (node (node (lf 13355786375) (lf 1134992876326158364) (lf 13355786375) (lf 13355786375)) (node (lf 16308986035) (lf 860290892853379092) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 7748479262460251439112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 909830483788398640) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 954876376337989672) (lf 5570453523) (lf 5570453523)) (node (lf 12685107357) (lf 12818448432) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 1098955282677366796) (lf 942183) (lf 942183)) (node (lf 3227955) (lf 891813886658396216) (lf 3227955) (lf 3227955))) (node (node (lf 88521223348365) (lf 8855401027962940342330) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 1044942872669577284) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 1098959680723877908) (lf 16175194347) (lf 16175194347)) (node (lf 3342691) (lf 990907372917112912) (lf 3342691) (lf 3342691))) (node (node (lf 126456052433063) (lf 1004393985495842824) (lf 126456052433063) (lf 126456052433063)) (node (lf 133605092925651) (lf 1099008066416705644) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896681) (lf 9002812839971183280166) (lf 16577896681) (lf 16577896681)) (lf 963886881576763476))) (node (node (node (lf 11476770955) (lf 8855301932278463594524) (lf 11476770955) (lf 11476770955)) (node (lf 2007225) (lf 1044957719029415956) (lf 2007225) (lf 2007225)) (node (lf 51133398294557) (lf 945830694042075144) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105537) (lf 111056043720752) (lf 2105537) (lf 2105537))) (node (node (lf 14295474325) (lf 1135026961187029032) (lf 14295474325) (lf 14295474325)) (node (lf 516151) (lf 882810542271004722) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 8117450174931155845132) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 7453367414664683094076) (lf 3473729) (lf 3473729))) (node (node (lf 778267) (lf 8043744292016778559552) (lf 778267) (lf 778267)) (node (lf 7315480645) (lf 1044943972181205062) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991999184944) (lf 8560117993903508357140) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3228021)) (node (node (lf 10994736874783047434250) (lf 1062924286098661384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852433491) (lf 7231790284410349322248) (lf 7852433491) (lf 7852433491)) (node (lf 16980599003) (lf 8707773021182350671910) (lf 16980599003) (lf 16980599003)) (lf 783705503087001616))) (node (node (node (lf 5301739535) (lf 8855446047466539712540) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 882796792805621798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766869) (lf 6789068428839538032652) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522833) (lf 1099008059235991600) (lf 3522833) (lf 3522833))) (node (node (lf 466953) (lf 8855364992568851546158) (lf 466953) (lf 466953)) (node (lf 565315) (lf 945857083193573432) (lf 565315) (lf 565315)) (node (lf 1621353597059760168) (lf 9002956940865608237068) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3408207) (lf 8560280145480326545468) (lf 3408207) (lf 3408207))) (node (node (lf 1564815) (lf 9298122896727891165262) (lf 1564815) (lf 1564815)) (node (lf 12249124504285399777292) (lf 1062972121162809418) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16443662547) (lf 8560172037099036901396) (lf 16443662547) (lf 16443662547)) (lf 878297594512916496)) (node (node (lf 129754989936780) (lf 860290892316508172) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327672045589) (lf 7748398197666958622728) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672121417788) (lf 828755795293700138) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8855256889685120040976))))) (node (node (node (node (node (lf 90117) (lf 8855301925681393827856) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 891789698409218060) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 801715503818473480) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664527069) (lf 8707746001783609655338) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13892722831) (lf 864786790262095912) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 1004418176765280294) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 7748299120674179547148) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375389) (lf 8707709977384637136946) (lf 3375389) (lf 3375389))) (node (node (lf 10537361555) (lf 8855401021365870575662) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 882810542942093372) (lf 1630403) (lf 1630403)) (node (lf 1908967) (lf 6789149498030877360148) (lf 1908967) (lf 1908967)) (node (lf 3244369) (lf 8707755023276515573828) (lf 3244369) (lf 3244369))) (node (node (lf 2214830097) (lf 9298167932724164952142) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 122609640030288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 8117477200926966628372) (lf 2007157) (lf 2007157)) (lf 878307490923020316))) (node (node (node (lf 4630585349) (lf 8855446040869469945872) (lf 4630585349) (lf 4630585349)) (node (lf 62125695639569) (lf 1098983321835044876) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553951382) (lf 8560090965708674318344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 1044932977064558640) (lf 2105591) (lf 2105591))) (node (node (lf 79724190736521) (lf 954865381221548072) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150620029082) (lf 1062954526829281322) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 801717702841729036) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 8117414170323392626744) (lf 3162411) (lf 3162411))) (node (node (lf 51131384569877) (lf 8855446061760190873654) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 909834889686761540) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 9002776801278559600660) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 9298167939321234718810) (lf 319523) (lf 319523)) (node (lf 6510223377) (lf 1099000918718709842) (lf 6510223377) (lf 6510223377)) (node (lf 16980549845) (lf 7231889380094826070054) (lf 16980549845) (lf 16980549845)) (lf 963877535123947578))) (node (node (node (lf 7305658333200028598407) (lf 8855220867485170778140) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515699) (lf 891794096455729172) (lf 1515699) (lf 1515699)) (node (lf 120410684874907) (lf 7453367386077380771848) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 1062952873400696880) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013723795) (lf 963886874261880872) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 120952655151152) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 828739302619283468) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 1044936275599687736) (lf 3359035) (lf 3359035))) (node (node (lf 121508719730829) (lf 9298239979323086733370) (lf 121508719730829) (lf 121508719730829)) (node (lf 129207314768011) (lf 1098986074036666436) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943791) (lf 7748434233061047418900) (lf 16040943791) (lf 16040943791)) (node (lf 3309929) (lf 1099005860212703312) (lf 3309929) (lf 3309929))) (node (node (lf 26940786663433) (lf 882780300131205128) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410953375891) (lf 7231754255613330292744) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753999134952) (lf 9002839861568947552294) (lf 140753999134952) (lf 140753999134952)) (lf 1135024766928781398))) (node (node (node (lf 7453250302387237781643) (lf 8265069172313467502620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2007189) (lf 1098959680724262932) (lf 2007189) (lf 2007189)) (node (lf 8389402717) (lf 9002956938666584981512) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 1098989367538040880) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 7084387489496965791790) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 105015306485810) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 8707754992490189996044) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 9002893916859104002108) (lf 3195205) (lf 3195205))) (node (node (lf 1319063) (lf 8855446067257749012544) (lf 1319063) (lf 1319063)) (node (lf 6241787973) (lf 1099000917913403462) (lf 6241787973) (lf 6241787973)) (node (lf 1153054011731837160) (lf 7453331363877431509012) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3449251)) (node (node (lf 12550758539) (lf 1004384090159480844) (lf 12550758539) (lf 12550758539)) (node (lf 64327135158341) (lf 9002677715489687502856) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 8707908129171172032550) (lf 16846250171) (lf 16846250171)) (lf 954842291477217296)))) (node (node (node (node (lf 90119) (lf 8043708236831480463376) (lf 90119) (lf 90119)) (node (lf 855780147877691534) (lf 1004413776973873164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206549) (lf 909801896485978120) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513900345131196) (lf 990885382684540970) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13892706439) (lf 981880382318559272) (lf 13892706439) (lf 13892706439)) (node (lf 4362543145) (lf 1098983323579875366) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811344028) (lf 747674507178983436) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3490077) (lf 891810588123512882) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 9298239972726016966702) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 105015977574460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 8560036929110215540756) (lf 7315742763) (lf 7315742763)) (node (lf 3293523) (lf 8560199085085080240196) (lf 3293523) (lf 3293523))) (node (node (lf 532513) (lf 8855401042256591503444) (lf 532513) (lf 532513)) (node (lf 1071978770998051014) (lf 127558314950736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675403390463279188) (lf 990873288056635412) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 107215269134376))) (node (node (node (lf 1105927) (lf 864776894657396764) (lf 1105927) (lf 1105927)) (node (lf 11289920815357227327522) (lf 1004393986301149204) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 712789) (lf 828737103596027912) (lf 712789) (lf 712789)) (node (lf 2056439) (lf 909828284765110320) (lf 2056439) (lf 2056439))) (node (node (lf 79724123619464) (lf 927847081589604392) (lf 79724123619464) (lf 79724123619464)) (node (lf 35738222026781) (lf 105015708942384) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709958095008) (lf 891789696731316236) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309867) (lf 7453367412465659838520) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736280084) (lf 8265006138411358617658) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15637995657) (lf 107758515519556) (lf 15637995657) (lf 15637995657)) (node (lf 16980484331) (lf 882786895388868628) (lf 16980484331) (lf 16980484331)) (node (lf 3473761) (lf 8707854103567829532742) (lf 3473761) (lf 3473761))) (node (node (lf 30239724216359) (lf 105014501302310) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1098999263142862940) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 909818389160394790) (lf 2023639) (lf 2023639)) (lf 963877535526600768))) (node (node (node (lf 9731907719) (lf 7822257242551085383708) (lf 9731907719) (lf 9731907719)) (node (lf 1466517) (lf 81370236452884) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029609626) (lf 8707745983091911983112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657838145) (lf 107757508788272) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161436819) (lf 1135023662652096552) (lf 14161436819) (lf 14161436819)) (node (lf 139101174472861) (lf 129757338239024) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 846753701128798220) (lf 7315726437) (lf 7315726437)) (node (lf 3277117) (lf 9002956965054864048184) (lf 3277117) (lf 3277117))) (node (node (lf 8117414157133615939724) (lf 8265069192104676802624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053962173196812426) (lf 1004413780866187334) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 6936804515414115024916) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408241) (lf 8707908158857985982556) (lf 3408241) (lf 3408241))) (node (node (lf 31339370061833) (lf 1004413776705437704) (lf 31339370061833) (lf 31339370061833)) (node (lf 8043744303020015894674) (lf 7748263089678137262088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753999036600) (lf 7453367402570055188518) (lf 140753999036600) (lf 140753999036600)) (lf 702640709391581200))) (node (node (node (lf 86321394720907) (lf 9298113862040845713436) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772796951) (lf 122606686961702) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241820701) (lf 8707908112678497615880) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 129749620490288) (lf 3383707) (lf 3383707))) (node (node (lf 14429642887) (lf 7600923345159537033262) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 1098983324385181746) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 8707773006888699510796) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 8117477222917199183932) (lf 3162439) (lf 3162439))) (node (node (lf 1269911) (lf 8043735292514105196622) (lf 1269911) (lf 1269911)) (node (lf 6241787917) (lf 1004418179181199434) (lf 6241787917) (lf 6241787917)) (node (lf 140753663525096) (lf 8560136008302017871892) (lf 140753663525096) (lf 140753663525096)) (lf 3391869)) (node (node (lf 1400973) (lf 105012756086796) (lf 1400973) (lf 1400973)) (node (lf 7852499029) (lf 747672310303211528) (lf 7852499029) (lf 7852499029)) (node (lf 68727329366109) (lf 846770192460939306) (lf 68727329366109) (lf 68727329366109)) (lf 1080943082922639376)))) (node (node (node (node (lf 1204359) (lf 7896161305839299887120) (lf 1204359) (lf 1204359)) (node (lf 35737416622121) (lf 1004418175020449804) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098995421161226388) (lf 1062924286098276360) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872510601273245884) (lf 8707854088174666743850) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 26939175854089) (lf 837769590141796392) (lf 26939175854089) (lf 26939175854089)) (node (lf 1581241) (lf 860288695306485802) (lf 1581241) (lf 1581241)) (node (lf 794719) (lf 7453232280287582666764) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 1098976173398556722) (lf 3473695) (lf 3473695))) (node (node (lf 14698373275) (lf 8265006136212335362102) (lf 14698373275) (lf 14698373275)) (node (lf 12027664488512300269574) (lf 1044957721713770556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 6567806583544469602324) (lf 15906726091) (lf 15906726091)) (node (lf 3227993) (lf 1044942872669454404) (lf 3227993) (lf 3227993))) (node (node (lf 6510092321) (lf 9298239993616737894484) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 134155384815696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662549) (lf 8117513229723985657876) (lf 16443662549) (lf 16443662549)) (lf 878307492130979886))) (node (node (node (lf 9597689991) (lf 981870486713860124) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 1004400583371014164) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 7305757404690416893960) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 1062950674377408560) (lf 2023663) (lf 2023663))) (node (node (lf 1204243) (lf 1008911876090232872) (lf 1204243) (lf 1204243)) (node (lf 1423205656064114716) (lf 122608700391472) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 843877) (lf 990868890009862156) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 8560172056890246201400) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 8265096210403906191418) (lf 86322065875085) (lf 86322065875085)) (node (lf 127556637982856) (lf 990899676537126980) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211023) (lf 990873288056373268) (lf 7584211023) (lf 7584211023)) (node (lf 3162467) (lf 1062960569982255178) (lf 3162467) (lf 3162467))) (node (node (lf 127005338427527) (lf 860264503768612872) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438002440724053245970) (lf 1099005860212703327) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 801731998506172454) (lf 16577781975) (lf 16577781975)) (lf 1135014321366990912))) (node (node (node (lf 5033517067) (lf 7600923335263932383260) (lf 5033517067) (lf 5033517067)) (node (lf 12685090965) (lf 990873288258060308) (lf 12685090965) (lf 12685090965)) (node (lf 6510321755) (lf 7748542312855034740744) (lf 6510321755) (lf 6510321755)) (node (lf 17249050817) (lf 1098986069003108400) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182981046450943836164) (lf 1135024762163740712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 860288695843356722) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 7453367388276404027404) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 9003056044246666379320) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 8265096213702441074752) (lf 270351) (lf 270351)) (node (lf 7315529803) (lf 945864779774967878) (lf 7315529803) (lf 7315529803)) (node (lf 62129722499121) (lf 828743700665794580) (lf 62129722499121) (lf 62129722499121)) (lf 3539313)) (node (node (lf 10920940896786848227336) (lf 990866691188293640) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1744981) (lf 666607514862911496) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 9002893904764476096550) (lf 8255135803) (lf 8255135803)) (lf 7895909104260166680592))) (node (node (node (lf 85771571798154) (lf 8265123215508996046876) (lf 85771571798154) (lf 85771571798154)) (node (lf 101717107957927) (lf 1004403883113906214) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890978005) (lf 6272559594774731063308) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408145) (lf 1098999263142838320) (lf 3408145) (lf 3408145))) (node (node (lf 466965) (lf 8855301942174068244526) (lf 466965) (lf 466965)) (node (lf 1153027620231151800) (lf 1004411580903374904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1062926485121794060) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 1062952873400860732) (lf 3391821) (lf 3391821))) (node (node (lf 1237135) (lf 8043744299713359953998) (lf 1237135) (lf 1237135)) (node (lf 7315431437) (lf 1044957722653294666) (lf 7315431437) (lf 7315431437)) (node (lf 7718199347) (lf 882786896194338836) (lf 7718199347) (lf 7718199347)) (lf 3539325)) (node (node (lf 1941693) (lf 1004400582834143244) (lf 1941693) (lf 1941693)) (node (lf 7852433429) (lf 6936741458422261956616) (lf 7852433429) (lf 7852433429)) (node (lf 114852675792889672658419804) (lf 1044928579018031146) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 8264925050528321617936)))) (node (node (node (node (lf 1597587) (lf 8855401004873196158992) (lf 1597587) (lf 1597587)) (node (lf 62126769446959) (lf 1044957718492545036) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151127) (lf 7305712368694143107080) (lf 5839151127) (lf 5839151127)) (node (lf 1007711) (lf 882803388063301680) (lf 1007711) (lf 1007711))) (node (node (lf 44533509398537) (lf 1008906378532012072) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124558541550665754) (lf 1004410480452206634) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 9002758782482003574796) (lf 1843423) (lf 1843423)) (node (lf 3211559) (lf 7231970454783723536440) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025421) (lf 8265069186607118663734) (lf 33537051025421) (lf 33537051025421)) (node (lf 15503843527) (lf 1099000917242314812) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 765693305882492948) (lf 16846250155) (lf 16846250155)) (node (lf 3473755) (lf 8707809066472044118084) (lf 3473755) (lf 3473755))) (node (node (lf 12953329809) (lf 8855446079352376918102) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192783) (lf 1044957723190165586) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662549) (lf 9003001981259928535060) (lf 16443662549) (lf 16443662549)) (lf 878307492667850806))) (node (node (node (lf 11208351879) (lf 6862972507520915324956) (lf 11208351879) (lf 11208351879)) (node (lf 16308920467) (lf 1004406080929234964) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357895706) (lf 8117414143935113560072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 103359462211632) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 963883575726948392) (lf 10134659219) (lf 10134659219)) (node (lf 12685107357) (lf 6375997488) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 9002812825677532119052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309875) (lf 909828285167910968) (lf 3309875) (lf 3309875))) (node (node (lf 121506840682645) (lf 8855419042361449857082) (lf 121506840682645) (lf 121506840682645)) (node (lf 6107553867) (lf 1044957722250641476) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 6936777493816350752788) (lf 16175194343) (lf 16175194343)) (node (lf 3178857) (lf 1062964968028782672) (lf 3178857) (lf 3178857))) (node (node (lf 126455515504774) (lf 105012487651336) (lf 126455515504774) (lf 126455515504774)) (node (lf 118211795902611) (lf 5460866824533992112136) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577798329) (lf 6936804525309719674918) (lf 16577798329) (lf 16577798329)) (lf 1008922877850550356))) (node (node (node (lf 13624254603) (lf 9298023790048298139676) (lf 13624254603) (lf 13624254603)) (node (lf 16443187349) (lf 1062954525352886292) (lf 16443187349) (lf 16443187349)) (node (lf 8389369947) (lf 1044909887320621064) (lf 8389369947) (lf 8389369947)) (node (lf 17248952545) (lf 945866977925742640) (lf 17248952545) (lf 17248952545))) (node (node (lf 116558702747794) (lf 1080987063388209192) (lf 116558702747794) (lf 116558702747794)) (node (lf 516143) (lf 882803389875388466) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 8560172032700990390284) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 7748515319844572790844) (lf 3506497) (lf 3506497))) (node (node (lf 778263) (lf 8265105220901695832128) (lf 778263) (lf 778263)) (node (lf 5033730061) (lf 1044957722384859206) (lf 5033730061) (lf 5033730061)) (node (lf 111225898279995991998988336) (lf 8707691946493453205524) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3277173)) (node (node (lf 10994736881380117200906) (lf 1098953083654496264) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5704933397) (lf 666607517010395144) (lf 5704933397) (lf 5704933397)) (node (lf 16980598971) (lf 1044926379995037734) (lf 16980598971) (lf 16980598971)) (lf 819734300642836496))) (node (node (node (lf 5301985295) (lf 9298167905236374257692) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 1004410480183771174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733455517) (lf 6936642381429482881036) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178773) (lf 828760193340211250) (lf 3178773) (lf 3178773))) (node (node (lf 10330428900450144256008) (lf 9298086850338686091310) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 581699) (lf 1044957721445335096) (lf 581699) (lf 581699)) (node (lf 1621357445551800360) (lf 8707854071681992327180) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3457359) (lf 8707854098070271393852) (lf 3457359) (lf 3457359))) (node (node (lf 1826959) (lf 8265123242996786741326) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 1098989367538212938) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 8707745989688981749780) (lf 16443662515) (lf 16443662515)) (lf 878307490117713936)) (node (node (lf 1433647) (lf 1004406080392364044) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 8117333079141820743688) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067245805) (lf 846770193803214890) (lf 139105067245805) (lf 139105067245805)) (lf 7084387473004291375120))))) (node (node (node (node (node (lf 155653) (lf 9298023783451228373008) (lf 155653) (lf 155653)) (node (lf 91277957943850287122169870) (lf 1004411577950584844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 828737101985349640) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664527037) (lf 909820588586516522) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745222795) (lf 927837185984806952) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558569) (lf 1044926379995160614) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053717661) (lf 8117234002149041668108) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 9002857882564526833714) (lf 3391773) (lf 3391773))) (node (node (lf 10537361547) (lf 8265123225404600696878) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 882808887433527356) (lf 1663171) (lf 1663171)) (node (lf 1974505) (lf 6936723450620822208532) (lf 1974505) (lf 1974505)) (node (lf 3162451) (lf 909834882237677636) (lf 3162451) (lf 3162451))) (node (node (lf 4362346525) (lf 9298239990318203011150) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717255) (lf 120952655151184) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798484) (lf 8707773011286746021908) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 963877533110681628))) (node (node (node (lf 1409392645) (lf 9298239956233342550032) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446929) (lf 1098955282677751820) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553853078) (lf 8707664918298619166728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 1098976173398310960) (lf 2105583) (lf 2105583))) (node (node (lf 88520417976457) (lf 1008908577555300392) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150619963546) (lf 1062972119015325738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321745) (lf 828739301008605196) (lf 6510321745) (lf 6510321745)) (node (lf 3195179) (lf 8560136028093227171896) (lf 3195179) (lf 3195179))) (node (node (lf 51131384569869) (lf 7600923351756606799930) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 909834883244310596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 801722100888240148) (lf 8389501029) (lf 8389501029)) (node (lf 3375457) (lf 9003056050843736145988) (lf 3375457) (lf 3375457))) (node (node (lf 352291) (lf 9298239996915272777818) (lf 352291) (lf 352291)) (node (lf 7583965201) (lf 1044957723861254236) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 8560054953404329705510) (lf 7986667575) (lf 7986667575)) (lf 1008913531397734458))) (node (node (node (lf 1122313) (lf 9297942725255005323292) (lf 1122313) (lf 1122313)) (node (lf 12416606357) (lf 1004411578487455764) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675210) (lf 882780299124572168) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 1098981670956531760) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161207443) (lf 981901273039798312) (lf 14161207443) (lf 14161207443)) (node (lf 16980123837) (lf 122610311200816) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 8560117989505461846028) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 1062950674377605176) (lf 3506491) (lf 3506491))) (node (node (lf 6936696433977169445004) (lf 7822347334334842257472) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173398212802) (lf 1098986069003329604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 8117369114535909539860) (lf 16040911055) (lf 16040911055)) (node (lf 3244397) (lf 1099008059235991632) (lf 3244397) (lf 3244397))) (node (node (lf 57727649128487) (lf 1004410478170505224) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605092909203) (lf 7305541231908302716936) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153056760913526968) (lf 7231970444888118886438) (lf 1153056760913526968) (lf 1153056760913526968)) (lf 1008926176385433690))) (node (node (node (lf 1155085) (lf 8855364982673246896156) (lf 1155085) (lf 1155085)) (node (lf 1098981675520901268) (lf 1099000914557960212) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6510321693) (lf 8560280116893024223240) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 115454224498736) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 7822257252446690033710) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 122607492530226) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 909804095912099852) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 7453376421863937851452) (lf 3260741) (lf 3260741))) (node (node (lf 1319055) (lf 9298167925027583557696) (lf 1319055) (lf 1319055)) (node (lf 7315529797) (lf 111057050402890) (lf 7315529797) (lf 7315529797)) (node (lf 132507124990184) (lf 846758099175309332) (lf 132507124990184) (lf 132507124990184)) (lf 3187075)) (node (node (lf 15772115115) (lf 860278797688422412) (lf 15772115115) (lf 15772115115)) (node (lf 46734814781461) (lf 6567788562548890320904) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 9003056034351061729318) (lf 16846119099) (lf 16846119099)) (lf 963849490866176016)))) (node (node (node (node (lf 155659) (lf 8265069165716397735952) (lf 155659) (lf 155659)) (node (lf 1071961176664260774) (lf 76972189941772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 74772159791112) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513900345000124) (lf 1044928579018293290) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13892968591) (lf 1008901980485435432) (lf 13892968591) (lf 13892968591)) (node (lf 12953526455) (lf 1099000915765919782) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520860) (lf 6567788564747913576460) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522845) (lf 945853783786258482) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 7084387493895012302902) (lf 14698111123) (lf 14698111123)) (node (lf 14228693186) (lf 103360469008444) (lf 14228693186) (lf 14228693186)) (node (lf 7181262891) (lf 8707610881700160389140) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 8707773037675025088580) (lf 3342675) (lf 3342675))) (node (node (lf 794657) (lf 8265123246295321624660) (lf 794657) (lf 794657)) (node (lf 999912930287337614) (lf 129749620613200) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936101522781798484) (lf 1044916484390387732) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 117660831105064))) (node (node (node (lf 2617319431) (lf 927827290380107804) (lf 2617319431) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 860280997248581652) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 794711) (lf 8117396129536604045320) (lf 794711) (lf 794711)) (node (lf 2056431) (lf 101160438923312) (lf 2056431) (lf 2056431))) (node (node (lf 87970662170764) (lf 954868679756480552) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723839311931) (lf 105015977410608) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 909804095509233676) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326251) (lf 882806687403638840) (lf 3326251) (lf 3326251))) (node (node (lf 85837127663781805736280076) (lf 8855301948771138011194) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15637979273) (lf 122608700489796) (lf 15637979273) (lf 15637979273)) (node (lf 16980517101) (lf 891794094777827348) (lf 16980517101) (lf 16980517101)) (node (lf 3490145) (lf 945866977925791818) (lf 3490145) (lf 3490145))) (node (node (lf 88859811084653856798556166) (lf 105015709261880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 1099000919389798492) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023607) (lf 91264834207782) (lf 2023607) (lf 2023607)) (lf 981891934036115520))) (node (node (node (lf 9664798854) (lf 8264979100320919928860) (lf 9664798854) (lf 9664798854)) (node (lf 2007219) (lf 122605479264276) (lf 2007219) (lf 2007219)) (node (lf 9224371956382669815962) (lf 9002893888271801679880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 990899676335603760) (lf 2105597) (lf 2105597))) (node (node (lf 7748434236364146507923) (lf 981902372551442472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548445) (lf 134153237332016) (lf 1548445) (lf 1548445)) (node (lf 7852597349) (lf 7748479264659274694668) (lf 7852597349) (lf 7852597349)) (node (lf 3309885) (lf 8707854095871248138296) (lf 3309885) (lf 3309885))) (node (node (lf 8117414155484147122316) (lf 8855365002464456196160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8634058124478159274122) (lf 108864469598278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 7231952420594004721684) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 9003056064037875679324) (lf 3457393) (lf 3457393))) (node (node (lf 57728186064937) (lf 74773166686216) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929188018558074372242) (lf 8117197971152999383048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753864818872) (lf 882796791798988838) (lf 140753864818872) (lf 140753864818872)) (lf 6862891436130552741904))) (node (node (node (lf 9731940491) (lf 8043744272225569259548) (lf 9731940491) (lf 9731940491)) (node (lf 65424767508531) (lf 860285396503117862) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718556701) (lf 9003056017858387312648) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 134148203872304) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 7822284274044454305838) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288176160) (lf 860290895269298232) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781927) (lf 945832893065330700) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 8707773033276978577468) (lf 3211591) (lf 3211591))) (node (node (lf 1269903) (lf 8265096221399022469198) (lf 1269903) (lf 1269903)) (node (lf 7315529741) (lf 990902975072010314) (lf 7315529741) (lf 7315529741)) (node (lf 1990771) (lf 8707709960891962720276) (lf 1990771) (lf 1990771)) (lf 3416479)) (node (node (lf 1941675) (lf 122604942131212) (lf 1941675) (lf 1941675)) (node (lf 6241820693) (lf 8117315064743311228936) (lf 6241820693) (lf 6241820693)) (node (lf 68727329366077) (lf 882798990016774186) (lf 68727329366077) (lf 68727329366077)) (lf 1134986279256391696)))) (node (node (node (node (lf 1597575) (lf 8855391997673941401616) (lf 1597575) (lf 1597575)) (node (lf 26941189333009) (lf 990868890211549196) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098999269653250196) (lf 1098953083654111240) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1056891) (lf 8707908131370195288106) (lf 1056891) (lf 1056891))) (node (node (lf 26939175837705) (lf 864791188308672552) (lf 26939175837705) (lf 26939175837705)) (node (lf 33539064487979) (lf 860290894329774122) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 747674509326467084) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 9003001997752602951730) (lf 3490079) (lf 3490079))) (node (node (lf 8043618171440365453450) (lf 8855301946572114755638) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736546106338197510) (lf 1062954528037240892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 6936741465019331723284) (lf 15906726059) (lf 15906726059)) (node (lf 3277145) (lf 1062957271447371844) (lf 3277145) (lf 3277145))) (node (node (lf 10805813393) (lf 8265123247394833252438) (lf 10805813393) (lf 10805813393)) (node (lf 6510223439) (lf 990907373118521426) (lf 6510223439) (lf 6510223439)) (node (lf 2007283) (lf 8707809040083765051412) (lf 2007283) (lf 2007283)) (lf 963877534318641198))) (node (node (node (lf 10134560903) (lf 1008892084880736284) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 860288693830090772) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 7453331357280361742344) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 1098979471933243440) (lf 2023647) (lf 2023647))) (node (node (lf 3422724115) (lf 1080969471201902632) (lf 3422724115) (lf 3422724115)) (node (lf 1423205656265465884) (lf 122608834625584) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 942181) (lf 1044912086343614476) (lf 942181) (lf 942181)) (node (lf 3162419) (lf 8707746009480191049784) (lf 3162419) (lf 3162419))) (node (node (lf 121506572230805) (lf 9298113878533520130106) (lf 121506572230805) (lf 121506572230805)) (node (lf 15570878600) (lf 1004423676336767044) (lf 15570878600) (lf 15570878600)) (node (lf 7584210991) (lf 1044916484390125588) (lf 7584210991) (lf 7584210991)) (node (lf 3195235) (lf 8707809069770579001418) (lf 3195235) (lf 3195235))) (node (node (lf 127005875298439) (lf 666607518017028104) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438020455122562727954) (lf 1099008064269221996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 8560090982201348735014) (lf 16577781943) (lf 16577781943)) (lf 963883583041880142))) (node (node (node (lf 9597722763) (lf 7822284264148849655836) (lf 9597722763) (lf 9597722763)) (node (lf 16443220153) (lf 1004423673115541524) (lf 16443220153) (lf 16443220153)) (node (lf 68725987057755) (lf 8707773004689676255240) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105585) (lf 909835981346619440) (lf 2105585) (lf 2105585))) (node (node (lf 10537312403) (lf 1008926169741606952) (lf 10537312403) (lf 10537312403)) (node (lf 532543) (lf 1004403883919212594) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 882782498147827724) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 9003074058645175894072) (lf 3408193) (lf 3408193))) (node (node (lf 778273) (lf 8855392024062220468288) (lf 778273) (lf 778273)) (node (lf 5436432397) (lf 1004418178912763974) (lf 5436432397) (lf 5436432397)) (node (lf 62129454063665) (lf 7748461254658811691028) (lf 62129454063665) (lf 62129454063665)) (lf 3178869)) (node (node (lf 1400875) (lf 1044909887320743944) (lf 1400875) (lf 1400875)) (node (lf 6241820755) (lf 6789068426640514777096) (lf 6241820755) (lf 6241820755)) (node (lf 16980599027) (lf 891803991053746214) (lf 16980599027) (lf 16980599027)) (lf 8855139796094808195088))) (node (node (node (lf 1171471) (lf 8855419025868775440412) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 860290894061338662) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 666609713886167052) (lf 139103322218715) (lf 139103322218715)) (node (lf 3457297) (lf 1062977062656868400) (lf 3457297) (lf 3457297))) (node (node (lf 270345) (lf 9298023799943902789678) (lf 270345) (lf 270345)) (node (lf 9445602264933595545760) (lf 101161445752888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621357445551800420) (lf 1098955282677628940) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490125) (lf 1098981670956695612) (lf 3490125) (lf 3490125))) (node (node (lf 1564823) (lf 8265105228598277226574) (lf 1564823) (lf 1564823)) (node (lf 7315628045) (lf 1062960575552520266) (lf 7315628045) (lf 7315628045)) (node (lf 16577896691) (lf 7748515297854340235284) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 1941645) (lf 860288693293219852) (lf 1941645) (lf 1941645)) (node (lf 64327672045637) (lf 7231889363602151653384) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658419772) (lf 801734197529428010) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 8855220860888101011472)))) (node (node (node (node (lf 106662426919046) (lf 9298122862643030704144) (lf 106662426919046) (lf 106662426919046)) (node (lf 62125695688721) (lf 1062954524816015372) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 801715505831755784) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 909824986230177840) (lf 909407) (lf 909407))) (node (node (lf 82208726765350394861289480) (lf 1080963973643681832) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 94905178124558541550600218) (lf 1004411579963850794) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 7231889365801174908940) (lf 1827035) (lf 1827035)) (node (lf 3227943) (lf 7453331383668640809016) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 8265105215404137693238) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165191) (lf 891820491177246788) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 7748398204264028389396) (lf 15772246187) (lf 15772246187)) (node (lf 3490139) (lf 9002956971651933814852) (lf 3490139) (lf 3490139))) (node (node (lf 15100813457) (lf 9298167937122211463254) (lf 15100813457) (lf 15100813457)) (node (lf 53331750412305) (lf 1062964968028889170) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549845) (lf 8707908119275567382548) (lf 16980549845) (lf 16980549845)) (lf 963877534855512118))) (node (node (node (lf 13355835527) (lf 7084333436405832597532) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 882810540257738772) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 8560136001704948105224) (lf 121510733439179) (lf 121510733439179)) (node (lf 1827007) (lf 945859281344233520) (lf 1827007) (lf 1827007))) (node (node (lf 10403094675) (lf 981897974504865832) (lf 10403094675) (lf 10403094675)) (node (lf 16980091067) (lf 14965932080) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 6936804511016068513804) (lf 1925351) (lf 1925351)) (node (lf 3326259) (lf 8707773031077955321912) (lf 3326259) (lf 3326259))) (node (node (lf 121506840682637) (lf 9298140900131284402234) (lf 121506840682637) (lf 121506840682637)) (node (lf 129207314800843) (lf 1062957277017636932) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 7231925398996240449556) (lf 16175194319) (lf 16175194319)) (node (lf 3211625) (lf 1062970465587003472) (lf 3211625) (lf 3211625))) (node (node (lf 126456052375686) (lf 1004400582565707784) (lf 126456052375686) (lf 126456052375686)) (node (lf 133605361361107) (lf 6272523563778688778248) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248985321) (lf 7231952430489609371686) (lf 17248985321) (lf 17248985321)) (lf 981902379597906006))) (node (node (node (lf 13624270987) (lf 7822347314543632957468) (lf 13624270987) (lf 13624270987)) (node (lf 1548437) (lf 1062930883168428052) (lf 1548437) (lf 1548437)) (node (lf 6241869853) (lf 1062924286098538504) (lf 6241869853) (lf 6241869853)) (node (lf 17248952513) (lf 990902974870536240) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 1135030259721961512) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 1004410480989077554) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 8117450201319434911804) (lf 3522881) (lf 3522881))) (node (node (lf 778255) (lf 8855401031261475225664) (lf 778255) (lf 778255)) (node (lf 7315628107) (lf 1062958370959122502) (lf 7315628107) (lf 7315628107)) (node (lf 111225898279995991730552880) (lf 9002839851673342902292) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309941)) (node (node (lf 12550791339) (lf 1099000913752653832) (lf 12550791339) (lf 12550791339)) (node (lf 51132995625029) (lf 7748299118475156291592) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 1062940778772955174) (lf 16846315739) (lf 16846315739)) (lf 837748699420753936))) (node (node (node (lf 9731956875) (lf 9298239962830412316700) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 1004411579695415334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 7231790286609372577804) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293461) (lf 9002839868166017318962) (lf 3293461) (lf 3293461))) (node (node (lf 3959660571) (lf 8265096203806836424750) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 1062954527768805432) (lf 614467) (lf 614467)) (node (lf 1621357445551783976) (lf 8707908114877520871436) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3539279) (lf 8707908141265799938108) (lf 3539279) (lf 3539279))) (node (node (lf 8191210140627507527822) (lf 8855419053356566134862) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 1099000918181838922) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 9002893894868871446548) (lf 16846315731) (lf 16846315731)) (lf 954870333050617872)) (node (node (lf 26941189349415) (lf 882810539720867852) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785989) (lf 8560054936911655288840) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067180253) (lf 7453367404769078444074) (lf 139105067180253) (lf 139105067180253)) (lf 9297996761853464100880))))) (node (node (node (node (node (lf 286725) (lf 7822347307946563190800) (lf 286725) (lf 286725)) (node (lf 91277957943850287122137102) (lf 909832137485139980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 846751500763267080) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664395965) (lf 8707773023381373927466) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892706443) (lf 954858784151683112) (lf 13892706443) (lf 13892706443)) (node (lf 4362543159) (lf 1062954526560845862) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520916) (lf 8707529812508821061644) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3440925) (lf 882803388868755506) (lf 3440925) (lf 3440925))) (node (node (lf 12550643867) (lf 9298140893534214635566) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 1004410481660166204) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 7231871355800711905300) (lf 1925227) (lf 1925227)) (node (lf 3195219) (lf 7748542345840383574084) (lf 3195219) (lf 3195219))) (node (node (lf 6509830173) (lf 8043744303011894837332) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 122610311200848) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238955417700) (lf 9002920916466635718676) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 1008913529384468508))) (node (node (node (lf 4630618117) (lf 783712100156768284) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795094032) (lf 1099000914021089292) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 9002812823478508863496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 846777889042399280) (lf 2105567) (lf 2105567))) (node (node (lf 720655664502898824) (lf 1080966172666970152) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 1098983323848310826) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 846753699786522636) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244331) (lf 8707709980683172020280) (lf 3244331) (lf 3244331))) (node (node (lf 85835946946058649289785356) (lf 7822284280641524072506) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15637995717) (lf 1004413780731969604) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314408036) (lf 828743699055116308) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408225) (lf 9003074065242245660740) (lf 3408225) (lf 3408225))) (node (node (lf 417827) (lf 9298240000213807661152) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 1062970465587028060) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023667) (lf 846767993437683750) (lf 2023667) (lf 2023667)) (lf 927848738507571264))) (node (node (node (lf 2751602697) (lf 7084369465202851627036) (lf 2751602697) (lf 2751602697)) (node (lf 16443187379) (lf 909808494965243924) (lf 16443187379) (lf 16443187379)) (node (lf 8191345281055680184474) (lf 7748515291257270468616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 891820483057057840) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 1008922871206674472) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 127558314950704) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 8707691942095406694412) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 1098979471933440056) (lf 3522875) (lf 3522875))) (node (node (lf 8117288054694580748428) (lf 7896134310629814681664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 1099000917779185732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 8707664924895688933396) (lf 16040911023) (lf 16040911023)) (node (lf 3260781) (lf 9003002015344788996178) (lf 3260781) (lf 3260781))) (node (node (lf 31338833174537) (lf 1004411577682149384) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361344659) (lf 7453115184498247565320) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753999134904) (lf 846767994779959334) (lf 140753999134904) (lf 140753999134904)) (lf 1080987068958376032))) (node (node (node (lf 1946296333) (lf 8265096193911231774748) (lf 1946296333) (lf 1946296333)) (node (lf 1499191) (lf 860280998456541222) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 8707854069482969071624) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 120952453726256) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 8855274920576303972398) (lf 14429642899) (lf 14429642899)) (node (lf 35738222010417) (lf 1062954527366152242) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 7748542315054057996300) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 8707755018878469062716) (lf 3293509) (lf 3293509))) (node (node (lf 1564833) (lf 9298239982621621616704) (lf 1564833) (lf 1564833)) (node (lf 5436383245) (lf 122609103142986) (lf 5436383245) (lf 5436383245)) (node (lf 140753663541484) (lf 7748479269057321205780) (lf 140753663541484) (lf 140753663541484)) (lf 3219847)) (node (node (lf 1053944579064422538) (lf 1004393985764278284) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158293) (lf 6936723444023752441864) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 9003074048749571244070) (lf 2072701) (lf 2072701)) (lf 981863889644093456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855364976076177129488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 122604942393356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364932) (lf 945830694041813000) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513899808129212) (lf 1062942977796210730) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1187857) (lf 1080959575597105192) (lf 1187857) (lf 1187857)) (node (lf 1515703) (lf 105014769352746) (lf 1515703) (lf 1515703)) (node (lf 1135030266232471708) (lf 6789149493632830849036) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3359007) (lf 990889780731052082) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 7822284278442500816950) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 990895278490615868) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 9002758786880050085908) (lf 16040960235) (lf 16040960235)) (node (lf 3178841) (lf 945863679390908484) (lf 3178841) (lf 3178841))) (node (node (lf 4362346513) (lf 8855446078252865290324) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998050958) (lf 129757338239056) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1675407238955302996) (lf 1062930883168305172) (lf 1675407238955302996) (lf 1675407238955302996)) (lf 123158389325864))) (node (node (node (lf 4764803079) (lf 954848888546983964) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357025861650) (lf 1004396185324437524) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 794709) (lf 8707691939896383438856) (lf 794709) (lf 794709)) (node (lf 2056415) (lf 990893079265738800) (lf 2056415) (lf 2056415))) (node (node (lf 87970662170760) (lf 963875879145439272) (lf 87970662170760) (lf 87970662170760)) (node (lf 68723570860061) (lf 107764957872176) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 76971183046668) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359023) (lf 7748515317645549535288) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663780156267462668) (lf 9298023806540972556346) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15570878660) (lf 945863680263340100) (lf 15570878660) (lf 15570878660)) (node (lf 138554573168874) (lf 909808493555744788) (lf 138554573168874) (lf 138554573168874)) (node (lf 3514795) (lf 990902974870585418) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 107764958093380) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 1062977062656868447) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 1098969576328527910) (lf 16577880279) (lf 16577880279)) (lf 1008913531800387648))) (node (node (node (lf 1138699) (lf 8855274910680699322396) (lf 1138699) (lf 1138699)) (node (lf 16443138197) (lf 945837291984273428) (lf 16443138197) (lf 16443138197)) (node (lf 1810525) (lf 8707754990291166740488) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 1044942872669356080) (lf 17249050865) (lf 17249050865))) (node (node (lf 1220629) (lf 1008923970718318632) (lf 1220629) (lf 1220629)) (node (lf 2072765) (lf 134148203995184) (lf 2072765) (lf 2072765)) (node (lf 7047258181) (lf 8117414146134136815628) (lf 7047258181) (lf 7047258181)) (node (lf 3326269) (lf 9003002001051137835064) (lf 3326269) (lf 3326269))) (node (node (lf 8117414157133615890572) (lf 9298086860234290741312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436432453) (lf 108858027147334) (lf 5436432453) (lf 5436432453)) (node (lf 62129722695761) (lf 7305739396888977145876) (lf 62129722695761) (lf 62129722695761)) (node (lf 3482023) (lf 9003074085033454960744) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128457) (lf 122604673957896) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206032956583854226) (lf 8707493781512778776584) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 8560172046994641551398) (lf 8389615707) (lf 8389615707)) (lf 7084252365015470014480))) (node (node (node (lf 10537246859) (lf 8265105201110486532124) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 1004400584578973734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 9003074032256896827400) (lf 8389369885) (lf 8389369885)) (node (lf 3195149) (lf 1098993765584617520) (lf 3195149) (lf 3195149))) (node (node (lf 3825377289) (lf 7896071250339426730030) (lf 3825377289) (lf 3825377289)) (node (lf 96718788228421268019740704) (lf 882810542673657912) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15503777959) (lf 990868890010124300) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 990895278289190972) (lf 3227975) (lf 3227975))) (node (node (lf 1564827) (lf 8855392031758801862734) (lf 1564827) (lf 1564827)) (node (lf 7315628101) (lf 1004423676739420234) (lf 7315628101) (lf 7315628101)) (node (lf 7852679251) (lf 9002857866071852417044) (lf 7852679251) (lf 7852679251)) (lf 3441021)) (node (node (lf 15906201741) (lf 860285394758287372) (lf 15906201741) (lf 15906201741)) (node (lf 7852433477) (lf 9002758780282980319240) (lf 7852433477) (lf 7852433477)) (node (lf 68727329235005) (lf 93463857463338) (lf 68727329235005) (lf 68727329235005)) (lf 6862972500923845558288)))) (node (node (node (node (lf 1204363) (lf 8043744265628499492880) (lf 1204363) (lf 1204363)) (node (lf 62125695688745) (lf 1004423672578670604) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 6936777487219280986120) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 828760191729549360) (lf 1056887) (lf 1056887))) (node (node (lf 44531361882121) (lf 927841584031383592) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439015923739) (lf 882810541734133802) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 8560036924712169029644) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 8707908135768241799218) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 9298023804341949300790) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 1062972120223285308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 7231889370199221420052) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 1098986069003206724) (lf 3359067) (lf 3359067))) (node (node (lf 12953329821) (lf 8855419057754612645974) (lf 12953329821) (lf 12953329821)) (node (lf 7583965263) (lf 1004423677276291154) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 9002956945263654748180) (lf 139104664576213) (lf 139104664576213)) (lf 1008913530592428078))) (node (node (node (lf 11208302727) (lf 1080949679992406044) (lf 11208302727) (lf 11208302727)) (node (lf 12550824083) (lf 828743701672427540) (lf 12550824083) (lf 12550824083)) (node (lf 104575551798932480008470554) (lf 846751502105542664) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023615) (lf 882808885621522480) (lf 2023615) (lf 2023615))) (node (node (lf 5570207763) (lf 1135012667535654952) (lf 5570207763) (lf 5570207763)) (node (lf 1548475) (lf 122609103093808) (lf 1548475) (lf 1548475)) (node (lf 876647) (lf 1062926485121531916) (lf 876647) (lf 876647)) (node (lf 3195187) (lf 9002893914660080746552) (lf 3195187) (lf 3195187))) (node (node (lf 121506572230797) (lf 8265105217603160948794) (lf 121506572230797) (lf 121506572230797)) (node (lf 15570862216) (lf 1044942878508122180) (lf 15570862216) (lf 15570862216)) (node (lf 7449731119) (lf 1062930883168043028) (lf 7449731119) (lf 7449731119)) (node (lf 3260771) (lf 8707854105766852788298) (lf 3260771) (lf 3260771))) (node (node (lf 100067236438150) (lf 1004384089891045384) (lf 100067236438150) (lf 100067236438150)) (node (lf 120410953392339) (lf 1099008059235991647) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 8707664934791293583398) (lf 16577650871) (lf 16577650871)) (lf 1008919579315667022))) (node (node (node (lf 10403029131) (lf 8265006121918684200988) (lf 10403029131) (lf 10403029131)) (node (lf 1515669) (lf 1044916484390510612) (lf 1515669) (lf 1515669)) (node (lf 53332555816989) (lf 9002920909869565952008) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105569) (lf 108857020432432) (lf 2105569) (lf 2105569))) (node (node (lf 14295408787) (lf 1080983764853276712) (lf 14295408787) (lf 14295408787)) (node (lf 516155) (lf 860290894866645042) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 7748515293456293724172) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 7305793462074738245692) (lf 3440961) (lf 3440961))) (node (node (lf 221199) (lf 9298113881832055013440) (lf 221199) (lf 221199)) (node (lf 6241738821) (lf 990900776048754758) (lf 6241738821) (lf 6241738821)) (node (lf 111225898279995991999184976) (lf 8117396136133673811988) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3195253)) (node (node (lf 10994520702000933650442) (lf 1044957718224109576) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5704933445) (lf 6936642379230459625480) (lf 5704933445) (lf 5704933445)) (node (lf 16980599019) (lf 909818389563260966) (lf 16980599019) (lf 16980599019)) (lf 9297861653864642740240))) (node (node (node (lf 3154255887) (lf 9298140883638609985564) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 846767995786592294) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 6567707499954620760076) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490065) (lf 1099005860212703280) (lf 3490065) (lf 3490065))) (node (node (lf 466977) (lf 8043708253324154880046) (lf 466977) (lf 466977)) (node (lf 1153027620231151776) (lf 945860937456959544) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 8707809035685718540300) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359055) (lf 9002956967253887303740) (lf 3359055) (lf 3359055))) (node (node (lf 1826967) (lf 8855401038958056620110) (lf 1826967) (lf 1826967)) (node (lf 12249052440094292082700) (lf 1062960569982378058) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16846332147) (lf 8117450179329202356244) (lf 16846332147) (lf 16846332147)) (lf 3506559)) (node (node (lf 15906349197) (lf 1004403881369075724) (lf 15906349197) (lf 15906349197)) (node (lf 51132995510293) (lf 7305676339897124077576) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658288700) (lf 9002812842170206535722) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9297942718657935556624)))) (node (node (node (node (lf 872488965) (lf 8265123208911926280208) (lf 872488965) (lf 872488965)) (node (lf 35737416572945) (lf 1062926485121916940) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568553951430) (lf 7748434226463977652232) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 97861903990832) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 82209907429036952849072140) (lf 1135007169977434152) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010609527555859234970) (lf 122606955659306) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 765688907835981836) (lf 1827031) (lf 1827031)) (node (lf 3424553) (lf 846777890384609336) (lf 3424553) (lf 3424553))) (node (node (lf 33537050976269) (lf 8855401025763917086774) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503909063) (lf 891820484734795844) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 8117333085738890510356) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539291) (lf 8707854102468317904964) (lf 3539291) (lf 3539291))) (node (node (lf 15101075617) (lf 9298239994716249522262) (lf 15101075617) (lf 15101075617)) (node (lf 62127843434513) (lf 1062972121699680338) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072821) (lf 9003056024455457079316) (lf 2072821) (lf 2072821)) (lf 1008913531129298998))) (node (node (node (lf 11208417415) (lf 7600842270470639566876) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 882786897200971796) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 8707709954294892953608) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 990895278289027120) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013707411) (lf 1008919572671741992) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 115455096930352) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 7231952416195958210572) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 945857082321141816) (lf 3359031) (lf 3359031))) (node (node (lf 103914386137229) (lf 8855446063959214129210) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410416439435) (lf 1062957271447494724) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 7453286327881157722132) (lf 16175194287) (lf 16175194287)) (node (lf 3228009) (lf 1098999263142838352) (lf 3228009) (lf 3228009))) (node (node (lf 1035927981531652230) (lf 860288693024784392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410819158163) (lf 6567671468958578475016) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443580601) (lf 828753596270444582) (lf 16443580601) (lf 16443580601)) (lf 1008923977362178134))) (node (node (node (lf 13624369291) (lf 7896134290838605381660) (lf 13624369291) (lf 13624369291)) (node (lf 2007229) (lf 1062972117538930708) (lf 2007229) (lf 2007229)) (node (lf 68725718605853) (lf 1098953083654373384) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248821441) (lf 1044946171204288560) (lf 17248821441) (lf 17248821441))) (node (node (lf 450583) (lf 1135039055815114792) (lf 450583) (lf 450583)) (node (lf 1564859) (lf 891810589130145842) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 9002893890470824935436) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 8560172059089269456956) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614215221262) (lf 8265123235300205346880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241738765) (lf 1062972120894373958) (lf 6241738765) (lf 6241738765)) (node (lf 141303419347177) (lf 7231970434992514236436) (lf 141303419347177) (lf 141303419347177)) (lf 3342709)) (node (node (lf 11745452171) (lf 860268902083624972) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045651) (lf 8117233999950018412552) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 1098969576328790054) (lf 16846315707) (lf 16846315707)) (lf 864770297587630096))) (node (node (node (lf 9731956871) (lf 819750793317302312) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 91265841102886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218709) (lf 7453151215494289850380) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326229) (lf 7231970451485188653106) (lf 3326229) (lf 3326229))) (node (node (lf 6107144219) (lf 8855392014166615818286) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 1098983324787834936) (lf 680003) (lf 680003)) (node (lf 16175145191) (lf 9003074034455920082956) (lf 16175145191) (lf 16175145191)) (node (lf 3178833) (lf 9003074060844199149628) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 9298140911126400680014) (lf 1318945) (lf 1318945)) (node (lf 100948774286038799349235726) (lf 115461539381328) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16309182643) (lf 8707754996888236507156) (lf 16309182643) (lf 16309182643)) (lf 963877532305375248)) (node (node (lf 26941189349391) (lf 882782499154460684) (lf 26941189349391) (lf 26941189349391)) (node (lf 134705007206611) (lf 8707628889501600137224) (lf 134705007206611) (lf 134705007206611)) (node (lf 141304224719069) (lf 882798990822244394) (lf 141304224719069) (lf 141304224719069)) (lf 7822284257551779889168))))))
set_option maxRecDepth 524288 in
private def p23982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1e1828346868b0c141a2438d89420e321c5c4a107150e46250839084f70b8413d427f85c209fa140c2e105010f2618383c8854f0b7c15342a185be0a8214fc2df053d0f4618383d087970c1c1e54427893e109a212c49f0849108e24f842284f30b8413c427d85c209f2192c30306490d26182834886970c141a543cf860e0f3a20fc49f083d108624f842085e70b7417942f585ba0bd2178c2dd05e1113624e844c889312742244447893a111a225c49d08953d6e1828f5a8957126c25544a9893612a2257c49b095d40c61819030a0130c1c80442cb832e0b2a7c4c49f1f113e361708f8ca08702bc01d81ba8ec71d542c546818ec61a02107c1b7037a13a4107504184160224040804ca07f00a4185503d81a61cb4185469f8ec61a7a360c7630d8140ee7bb822ca07314fc2b150378b1640d618586e70eb940ce33e875ca06301042778324a05f0224042801c86170be418544ad88fe12b2816cd331c7e047c659502b87b20fcc1f78d74879b0c1c1e6502987e60fbc6835027830a0aac812c0fd02553c661f38f18a04704ac346c6df0d19408608085d3075a10e280fc5db054114ee29d853909912f7e038814c9777407c5ef8123024a2eea5efcbdf023e2f3280fcbd71782048461d501d9afa0f6c78e4f479b363c841f28f46879b15fc1e6501b860e0c042094ef78c9e14b43054ee3893e16cc18f84249adf35bc77b83e51dc539be7298d3907ca39ba1e6c0cb07994066182851d09910056260801503790a8e16f82a2a02f00dc02650158a16014425d81d90e721ab636886aca02703041e75011802a0132807d00720154036009804ca01700dc0de5009893a127c1e4500789da13a431f500583ba0a82116c1a70459400e18380c107993e5e3278f96a0030c1c1e64fff8a5613227fec7430cdb1c8c3364ffb89ca06e2103c077040d0a9616f82a49ff30b7c2ed82a49fef065403880ac84230b8c1084ff585ba065c1784ff3899e13e20ebc1a500a2075a7f8c20d0a8f151c2a184c89fdf069402881da8963196c2584cd99fde3fc466c835919f53fc67f78ff106ae33727f8c35d1fdf33ac674836f19a5349e6938fed81e230127f5c62b0c42172a7ccc2df0aee15ec1534f1f86be0d6c78f4053834a014c0ed46e78e461b9a33ec7230cf91cb6374867f8da219fa342c64b0556061408082d70e4a1c9c39687750eda1cbc36186850db63e640958f510452033c14182648cd713bc3354fe98cbe067c17b42058a6a0b6c10e807704091d2e3b5876d0e953f9e04080ac85970b2c7f2c65305ed3f8e32282ea9fc3124c32383a7094d3f7e0cd82f68c2701c40378613007600727eecca903e238da7edcfbd0c9a18fa7ecc3030942127c1924fd18cbe3f427ebc5bb0b8218fa7eac05303b13f4e0ef81e106951ad62b883f3016a16347bb822e81631d9435a40ab8162059405547f1842e08843f84fd18936067c2584fcf81960f42137c2d904dd3e6e16a8f9a807b0c0c01e808d064937d60d281a71be93f36139866a9f9700747b1823d04f93f2602d83469f8f042408283469f8b127c7b2801d020605f2357c7750d5d3f0e24984a702523f063938fbf8eda1a127dec5d70baa13227ddc19b010202ba7dcc05b06913ede73583591cb13ec67db8f151f623c127dbcfb706b60d646794fb79e660dcc6724fb58a320d142ee84c89f6703fc21d4fb186c20d6466a455d8a6a085c2ae438f894202341c74faf80b60d2a7d6c5dd077a11227d5c2d10c213ea67d48f1506e233ca7d4c36f06ea33527d3cddd06e63252788ccef1e7a0dcc7884fa5810202aa7d1c49303263e6c2538fa18db63e7e397872c9f3b066c0574f9b83260bba7ccc5d302020a6a7cbc5390c7d3e5624e82df0bca18fa7c9c5030b85053e2ce860c829b05340b0814e9f230fec05a80d2862f137401883168b9b14fc2b345c98b9a188c2e447458ec21d127c7c5ed0b191996332875b0b193e362db80ed04f93e2e1f380b701a53e262db80ed08453e1e2dc85bd0c7d3e1629e85669f0717642244f8182d2058c211863f0772146c2644f7f893612c27bdc3051ef53df6272827584ea15ae01f81bc8acb1594312856a9ef7147403083489ef33de46b782591a953de612f82511ab93dc62f182a0800b001c0028f70817702f405d817c9eef1ad43b28754871f15241c74f7585c615241084f7385c6083a7aac4a10a920e4a309c133027201bc0be80bb1ea9184630886210c253d56039801d026604e47aa4f718ae208b2375c4a1071d198633086ea8003001c00084db03593db61808f6c8d471d943514f6f8a1614246fe47098cca1c2239ec4f90cc7198c39e46ed8cc61bb234dc7670d353db6206830c84170b8c1054f6b8d361d9c35246998eca1a62353c6b90ec21a9a7b4c4db09f13d9e39586758e9e19d27b2c0e701d600727b1c0e901ca007217bc2dd05ed3d862ec8109089119ae02081bc85db0b5417646698a6a0e84323849500ee064425387250e5619ac33487170cea1d3421d809f06c2156a7afc5550aa63b427aec16302d6052a7adc10502120d2a7accf591d7a0dcc7554f5986c20d6c75a478182ca05b40a547798ef21ec43bd821d0f251de63bc879904321e027abcf570aa6153c7204f579c86155477e4779843608943bc4f55807e05f27a9c3d707d2364a7a8c19305d5) (q (ReplayFast.packedGroup 6 0x19c0c1812ca213188c21251079efe0594375509180f64242835c6eb07220cf483551058c46440e3198562a20319342ce85c6a1ff195c2e350fd80fa01fc00e501d8cae407287dc0fd21f3174414d50f788a60cec1ca8f2ea1eb0b1c17b50df8b4a038c0d64fe7833602047f390df1ee53f9e0f58fe6a1d7066c87550f3852643aa837c2af20dd435e15790d6a1e33d8c00e823304f9437e31290dea1df08dc15150ed9eca1092617cc2f01e2356a875c2c105e13c2666c87671e120dcc79b40c5819203140be50e9877e1232841c8a711be420c41b487788c611942298876a1cf0edc20f50e581ae0072871c0d902894386231846508c221aa86fc2c105ed24ee2e885cf12753f961628fe4a1bb066424084aaa157022c29e90aa9ff3152404683909ecf0afc7fc46938306190403386788d1f3d9c04f4667811206bc10841278d26027a049c3b70845024607e82d70306024c0938091012a1a3c34080fa81271a1c34186810cce024c07d50cd8a92433286dc65f095d43662e785f88d8b1b1409550d78a4641ba86ac6fb0e55434e07684249fa7190c7e950d1a05e0842867c307060a111a866c08d0421432e34886fca19304340be50c7889643160b686eaa1871a3409646c58d161b12837c0fd0ba241bc09650c18d1a17da85fc1df1ee542f616b86c30cce0a6c06e822904f942e60b6844a9fe319f43554781811a3fc2007c00f0d5517360f785cc81531e040a590b9015142ee025801ca103066484050b98096040a85bc19909613f2e7e5801ca16b3f2c02650b382da02ba858c19d096142be08982a29f6f3edc72550ad833a19447bf50ab863a0e42854c319065d429e06f86668253034409450a58e321c9a851c2ed214304b484fc68b0db519e62918678a13b05947bf509b8c9e14b42e650998c5a41c2829c65d1fbd0a763289052820b03f414e41038206041400e429d855e0a727f2c19b1fc91a4e33a8692a12f1c6437c4ff9820e3fe284accb319520d5c65650938676424629b8380a11f197417b508da11a0dc41af8e48a11b39341ad8e5ca117178c152467980ee14d433c508983ba41c40b68ff8a10f03f4155812ca10b0ac432282ec8abb01dc10c809e84df08a4137420788ce190c18840a18e561ce433a87250d5e088c03b85350aba081c0e480a0a10703f414ec5d10539420632d84aea0ff1914176907d8bf21cdc36a44398da210e283dc5d3067610ea83ccf6304fd41de2f2844ca0eb01b400e504f874e0894827467785da19dc04f423f8bbe042c11f82a6a0e70204838c1dd1ee5417e291864108de03fc2e7833b0bf2417c21d506f8bf21a363468772a0db02047fb506b86361322834c03703753f4e7e98310a0cf13940dd506583323dfa831c109089541860b680a8a0bf1b443b8505d86320e3282dc0d10255416618c83910c66109282bc64905d919de33b86daa0ab02047b9505389064072828c0812009413e32582ed1f433e84188504d86ca32a2825c12d1f820c423a9c6dd0ea54126145821f05d140860ce8f7ea03b0664257475186223e7c3a8501581020774802c53f1ee53fc62a48f729cdf40ac7374fe38e121b927eac5cf08713f4e2fc87370e4d1ab635686949f9700cc01a817c8c3f057c30f4679813e156c33c87529f8714f41c84fb5802201327d9c4d5206d3ea629e85609f470c642124f978b9e1d227c9c53d0ad13e4601490368d8f1b1c3984f51834a4052342c4570d093c7e1708fca8cd3114c3344f1185c63fc235ac1a70d691fc60c38fc28eef40ac80e477585aa3e8a3b6cfa91e2112b624d84ac8ed71254810476786c23c7a2ebc5d71f2d081e16d82068ecb0b8c802476184461fc23adc2d51fc51d3e2868fd48e9b0c147e94749892a3eca397c3051f691c8e0148f908e3b16a47c944a78c9a053a177c2d505dd076e0d281da83b306940ec43118926129a138c2fb062106b616c82708347068c0d6422f834e08ba115c1a704551b7e16a8f5085d70b5417542e985aa0ba21d9c2ff07650c4e17d8312862b0bec18a43af85fe0eba1d8c2ff076110de24a84368877125421d438189320e02348c6df0d211b7636f86dc8d8f1b7c36346798dbe19e20afc72f02bd1a2e397868a8deb1cbc37a46d18e5e1c7233bc72f0ced1b3e36886ce8d7b1b4435e400f8e46003a385c7230e151ce63a7874c8df71d3c37d47378eda1daa38cc76d0e311bce3b686f28ccf1dd433347178eea1c5a37bc7750ded1b0e3ba86c28d7f1dd435f47358e921d6a38ac7490e291b2e3a486ca8e431d8439047038ec21c0a359c7610d651c463b387108e031d9c38046b18ece1ac234bc7650d2d1c163b287048c3f1ddc30f44bb8e6e12ea399c73509751a5e39984ba8d2b1ce425d415f8d2a057a349c69302bd1a4634b815e8d1f1a440af46678d1e057a007c667001d411e204904485370b5c14d429d85ae0a7221cc49508710dfe24c837e870712641c143b585fe0ed27a9c3f11ea5407e16f901e9f0712747c144b1893612c2809c30720253f362778fcc9fc306447f04f9b8c963e6a029c50d00a53f9e0cd8fe69f8f0c147e34fc9860a3f227e7c57f1f9d3ebe1828fae9f730c147dc431785f60c5a7d6c49d1f593dc616f8f709ec311f47b0420d85c608321c9c4a107250c36182830c888b1274222504586020c321a6c3050699) (ReplayFast.packedGroup 6 0x275c5228b3b16b62d8c8a58b7c9637097458d4b6386b6411c8a58b4696b7098c5dc4b3b96b60d848228b3a96b7275c522840906c22cee1b98b269627136c01681c903450eb640a8821075a206a57dc25d0c152a265af9031151128b62008a2c948b29241aa8a4c9457127c25084db09b228ac8188a4495ab0dac5b34a8da1960e0252cc24b04ae2b5250dc49f0942136c26c8a7b20622c82502c6970ec527de24f84a1151a40c45b149f3893e12744f949d7a2a6275c7b689f7140a0d6c59a4a0586be27de5b78371164d275e524835f14a90c5618a8a04881b12742508fc8862b0c548a984031736103452c80f113ae0ca45ad8419080e2e945c584a513ee0dac50d4315862a451a563c42f12d10c568a9900917360f5c8a9825922a605dc31381690c6a2bec18a827d04be2c4c17a8ac7121f0a24145890e958f2b1c4564315849a454a018c03109ba0c52502cb3b140a2dcc1a78b8aa2a7189c8a8c6350b85453e01c8fd8a29b100c80446658cca1b928a5c603093612742058486a293101451643d1893e12742508347068a005c26183d0920f086c483460f84ba183a1a6c49d0942018428e834ca28f411459d5143893e12748a24ff3a06616325d8c0d9029127de24f849d0936265425089f712e92b1e1738ac6944f1c443714a05893a12847e4914114360dcc5d849fb8936127c25089fb10320e5440449fb8746126c24f84a1073225d24fbcfc906762dca374d14704c6451c50d84cf144e0fbc4fb903722861ba44fd49f7893e12742b6856f142627ce06083d08dd3133c374824b13ee27cc50285711fe6162c39a8740a28f286c26789e300520fc418586e50dc61cd43319147144e3fcc50289f7150e090c4f951479436278c01484cf07e20c2c37186631fe6281412c89f6945b127c24e8a2ca01315e48044a2d81820f2a374c25704b2090c4f18a2713e600a41fd867f8ae202d418586e10dd21b94058867f145945161838fce940b07344f649e7940a40c44f35143805209744f15141893a128489fc51306893fce267849f09423fcc50290311ed2279a84ac5e502260a92002c4d50eaa1d7405886e7000a0c2a846d08d212934be63a8d2f06b634aa89ec6550b9541860b09060a277133442251398062068a881c70b0d75428e88185c29f17047c7c54bb58bb2111258cc51306912c562c2852309e92bfe25e81ba95ef14741a54aa7890e04242474aa38212113251ccf8f023e1d7433e8f8a946b447c1d846b383c6043c14f469d8346089c359869c946310f48094a2d8e6a08bc39182af0b19288e39a8a86943b0d6450e493d830a428a1dac0b90ae60ed2006c00d045d214649e894108ae21423a3c7350e8d1a5611786bd0d2927a605886c893bf40d42c642d393d2092c5da82d30492090c51189df15de28d457b8aed00520fec81a8f8e93bf092412580f313be28e40f58a2d226628c2511c243049209345118b1915fe07ac5539133159927a64f48a1d04862bf41248b1503d62a8c564913385ce04640e082e305ba44ca4f4c1f513d2090c4fa49e9849207b44f4811905c60b744fc89eb038207f41738882976b2ed426a84d113fa07d459e4bb5a272134c1268a2303ea2ed289cc24d168544de00b80729f1f0f9c2b78f8ea26b0f8c2c5513383fa220a4d9c4d9136544c60248ffd09ed26ce2aa84f6803f26cc011801f13f926ce4e08027136544be14a88a68d5b14343568052a25b12f4297512b898614ba894c225043a23b2893c5131f710f2621e83c8a247025402451218a3a01840f34a758a161a5a08cc119222629d2543c4cd150d447e38486f08cd304042e9866894eb29d417082e31ff60cd2545c6290c6e16842e14a878ae2211253ac2e105c629c62778041037d29b628285c294d3144c7d74a6787a64112514c01100e5279626c8270935710f47d7485b8aa222d2422c3f30b1517a6203904485a70b7c1708299819615fc12042018a2614ba0ffc7450a4d046631882df0c520b8c16e811903d607d40f88a6914ce2a1c53a81ff14e209641218a8b0c1629b42f68295115223a4109892e83ff04640f88a7503d6299c53481f505be18ec31482e305ba0b9c0ff824d14da0a5447188a1042e159c49641ff94ea29a41738a870c6218ec31482e305ba2a2c30585ed11ea22dc10b856712cd046688f8a2914d22114538912114ea0b3c124825f03e607a41668a6d15162a1c53384d102320fcc08ec571016a0a1c891411989a227944d582df05a60b8417182dd10b6046408e83f3224a228444a8883116e0a64135826d040207fc2f4861ea24b15c405a8289224708b4058876290b70b8416e885aa24329c45348a2913ca059c0b782e105ba0aa408f82e7028a216e41588478512211a422ca69223e28a44f2863105be059c0b782e305ba094412c824314ea05145458a6d023e21144158849107a0a5410b8a6710b207b477b885b150d211653a82df05c621140f68a67052a20a4109883a908b2a2c53a86310c520b8c543860b0bda2114109883890b717b442d511f84ae098c88c4fef852a142c7f7511d8c5218dc2e54ff389b23fca88dc57301720eca88cc6290c6e171a88bc5710b15445631486370b85444e17082e3222300dc0db46bf8d7e1b4a33bc649031e089433b510f878a109a886c5d10bf142fe00e902f217d19a610e8668a217))) (q (ReplayFast.packedGroup 6 0x1d3e0c29084840f061c10344ad8ca212b20d2c1a50e9d1b7e32586de94bf020c7e14a59893a3d8252ace0d03fa376a528c16102da02b2522c4d909b6375251dc0510a160762517c4d5061528ae21e834a9437131c7b2801d06421092054c1950151284e043838c940b16dc86949fb89be138431f49f7832e43d24f3c47b13cd27ce0ee909493db016402a8f7287070c4486a838293cf0edc4f1c1090891275e0b58163028d271e28784c893730a3c0dc41a389b6068a4d3c9a706de0d6477549a79dba0d7476c49a58a8213224b0c62d0dd51a3e10e8077074e1a3c7f047758c961dd20cfc19f21b5241e312862d0c11216e32685c2908b12748644733833a02b2374c5a10b911ab60c290868d2f15c411645638ac6453435686970bd22e5a34bc6ad02ee1a5c2b184190bd205ec0b48b87015a27ea356c1770d2e158c24d849f02d205c424e844f0d5a10647b681470dd2119422e89948dd3126c24f849d10da114c43746ad8d2e158c8a68a1306d62e0a34bc563229a05dc279840d0bd21a5c3568b6b06a22e0a356d14d0bd23db434b840d0936127c0b48171093a10643568b67086a2654232835d08c621b45c789990c0a0522356c6390c4e126c24f84a1094a25d41cb856913351a5e2068b9716de106431c86270936127c2508b8706fa25d41d0856912ed18f638283b28c1f106488d456382ee0c3c279832e881702d42b8903b150d0d361cb88be84e709cc1f883f3168d09ce1ed8a6707a640241f88b3082ef05dc30784f301e2001a0bbc34d14fa00dc13981770c4e05a431a8259049a097c2b182f504fa2c2455a81b70c7a05ec31384f3039a0b9c10781ed16be40e442d434d893e12848188a81069a1554535434d8942127c818832914f613cc00383f1099e00a418586e30cc61ba427a427384e6130424f84a109e627dc266834d20620ca453d89f707de102c7c880068817127c24e856f0ae21a5c7e786ac869b27dc205856309e6001c12186ad016a15c44838a870eaa02c4117834d052a2a72205c4f30c4e18d414185c4869b0d340f681eb16962d7c1b0840a84e713cc8a78a7d006e09cc35691430d2e001c805906903f609344fb856f046608d439984cd07ce162c590875506021a8c00e84c9009e077c28381d915391cce2b784cf00520f9481b4273a29e29f401b81770c6a08a4139827d037909ce8a78a7d20161ccc12c89f7099a29f42b8827301621d5442246ad893e1284356490784a22c22139c26704e62b8405a822c8dd318d427986270dd2170a399c4f3000d1ba612c84f3000e136c26c80f30ac51ab6570903114dd1a5e24f84a1150640c45aa460f893e12844e390311371158e24f84a115e640c4539440b893e12844f3424f834a07f43a7400788160c54127800722a607d452f85e91482133c4288a51145612742508fc91492142417f825f049a28ec51981a70ae602e434a829503d628ba205c00703ea093c00381410c5e189c24d849d091212342058afa87a31cec27a43ad8c161232003c24f000e278c374904714010bf60d284cb14e9093e3178627049e0f4430783d1049e0bf413183ad17722eb42f88b1a875b0eb42f585ef17150eb65d485ed04ba2c4217ec3d1049e001c18a86390c5e189c0b481710ac6269c1d682fd142e2ea40f881eb0aa20bdc5888aa1054a259c4a182e7052a29621d6c63902f6189c0b4849d134a154451081f103d60bdc7b9890712c10bf64d3849f093a1ccc2a88a21075a07c40f5840d162e2a945bc8697034a0bf41838fcf229227cc5748b410ada0a5426786ac8e67126c39949a7893a12844f68acb158a0d747e48ab68e67114c4d3469796f210d45cf43d194aa093c52f800713c612742508fc906ba2922127c007001207d44f140098c4e18d413182570b89001e00391410012093c00383150d2e0f44532834d145e142c0d28a2b0996286c1e9873307fa294417f856f14091a5e004824f0d2e275c50dd0450e65275e203873290a30ffc804473386e6290234bc24f00120f461ba8a5480130c5412784cb000e0d3424e84a107a21a5c516800910a22a6c50d8b31034a142c17f87331ea21bb40fd8347068a004425e8fd91642106418b81bb14f521461b9824e80130dcc5168009166116162f585848d2f0f441b9837516690f4631a8f6d0c4e170a127c00700ca0c5452f824f099e1a5c5a0424f862a001c52f83d1173e0d3455283ad00ca127425083450a0e1a5c5a08027049e1b8418583e316b5093e0d2824e8d2f0d3482386968d3b07f434e469797522a943178627093605a40b8849d04c62ee4304825d04960a9458b814b15d20a542f78850875b127c25084db09b22a22127c2ff0d2e15cc2b78ae9049e2ee2004c5730ade2b741278b46800f275c5228a2d00ca0c5458380070012009c59d9047164e2cc450d8b73075a0f4c2058b47099a15bc0f68a9b0a1a28121d6ca2d208e2cc418a8ab300ca05ec0b48b2d015a155404c83ac9677009c5d29047004e0d8459343ad893e12741d64b0793ae2914516831516762d8c5838b9f0ade0f645cd8ba5a08e2d025cdc4cd206d2e2e12e8b16960f275c5229047062a2d8c2668a2d17162c9c5988a1b05fa15bc12e8b0703da2a6c0d286ad052a092c56e4b8b86ce0d6c5b34b7d817208ba5b9c49b02d205c424e825d0a5a121c871848c96c7) (q (ReplayFast.packedGroup 6 0x1a8442b843912552a768da91888a9746a40f682590a1e18b431c86250c660a3c54e8ae910b6137c2a547778eee40ac1f883d71b2d2576704898e9273404c23e9164924700dc76548ff8c5a18cc213816b089123961f38cd69083239447682ab108123e626a802907f640d42c7434d96be0e841a648f18426088447f4753842623e2380c2cf1ded19be380866e8e73020405344e989d206e2356c5570d591afe36c8923121224fc4cd887903560aac86f86bf05d11b663a99190829f053c368c3a10d5b10b44ae414f8a623e6c36d86d90d161b4439c85591c12053c216899710e224e407f85d311e21ab2704c42f1c11244e1448912a37b0a2448a48f186aa10ea3a8c8f104260884484455b8c8e1d442ad51bb8aae22d43cc8ed8a3730ff482247918f2222ca8dbc89510fe086c44e518fa31e464280fc231203d46d61d091a1885a23428c4c8b311b646848c451b38856233a2abc6470aae0c428d8c799116940de316862504a240da3a9c7530ab1415e82b918f8ea6463a8d4d1a9015546be44388ad043623228d6c42d12ed46ae6a68d5d07c635528d4c59f22f13b2e27481ba9d6f008c7d94eaf9d5e0fec1f28eca9d5f3adc1f38eae97bb15bc2b88c1e97b346a45ec8bdd07c62f8a8d4d1a907f60f9463151a9989a0f9c62351a79ca60fcc69551a5880245928d1c56f0b1923c64b1821711e11e6645382ab106d1e4646d821b11191e263c487910f62085c3c947918442084c3cc47898f221e2410d878aa34322cc41a82ab1149467e2cf885aa33b189431990929e933d2479383d91e353d261eb83ef1e91466e01483fb1f6545de2bf9176a3330aac3d2519786a60d94724514b831606348a5519587421dd26c9cd9307c635da21cc0ff0ba610e28c9c62d0c4a094412c860c8b3318b43198598a3231924177518f8c92156a8c6c0bf01b515663248558a31703c46a551898c9215643a9905692830c0c1808330909b250415682b1109925064a082ab10f5461e16781dd0472407a346c68d0bf1461606085808de71bcc39346c7840e1b1c082515b821a456a6eac35b1d75139e2738dd4a307118c188504b8f9a2012784c4790c1133660c8904a8ecf3364784876706ea0dc4786504b80ce1194825505b867633923fdc0d902991f3e236905a8f9b1f343e782af0ff53a7674d8ea706b23a723e6c2ad05621f328bfc399130144a6894917f12a946060c581810f9d45fe10c88fea2fb143c297517b856e0a928bcc62d0c4a07d40f8860aa2ef032c1e75175803201ca8b9c161095d435e32090d68fe71fcc8ba822522e51fce3f98822a2eb258c10c8908a2e7087447847f38fe6086c400504f8c66413c4d25171863a010a5bec57116f945be16680d502893d6631686331eb145b603690c8a2d70adc11886b283c7078c03151698c920baa260c3030981459e42b892b055e25928b2c0c101b5053e316862508f2053a8b1c4e70649456e8ad844c89830c14260916181060e328afc3a122bb0e5c431515b88960efc247515980fe010a0dfc03f037d455e1dd842290eb11942298874a2ab065403880a695f7058c57d515392ce2164157892ca1db3ff4876423d899208f483a50cb82c6432a8a5c18110ad443e2bd910ea10f07d40554b3b96760e841cb894a870701ec1c144c18982421a0dfc63b0c5a18e431281bea28f145c1a4513980ae01540be41bfa00e06fa859c1612165443e7e78412a1f71ebc1ca87a6a1eb005c06d50c982c64322475c39b11d5438e1cb833b1e650b161628fe8a07311ec81c45998b32160286dc6250c6629b286ac4791f5927a64f482b2a15f08e485750d384fa09ec07481baa19705cc05750c982e602b284bc16b1f05424e2cf85c6a10f13142a5508584620a8a83dca6b055e03f4362504f86323daa4d2c5451349412611c82a2a08736541eb8d7aa07718ec31c80bb01b540e61de89e2a06f0964305500f8c5a18cc1dc859b0b0140261de85809ffb0c1c181841e9f9f0c1c2bf84c89f8308d413e4fa18c4a18cc2ca8f91851e171a7c5c2290b013dae1dc841e9dbb109476e841e9ec329f47afd09715013d66226816b084d1a36346812a9ea341a48214f1f831a06243f44eeb88fe105276ec0e7079d3b663258fa10dbd3b3e23a844a9c1310b44c54dd58632152a663c0c702f92ee652a85531bc607f470a4bad9eb2331c65f835919812e962f885ed1d9d06967b581a481db03b413f4b9f87c638225cdc4dd22712e5e0b18f7e97170614158875a82a31c6436a413181fe430c86c412f825e05440984b7388ce081c7e08130807b40c401e820a96c73d7c76285511d852d7e460839511b52d6e45a828711392d56464842f11b52cee4b1839512992cd602081ba960f02145834b1b901e0e54411491f81c2037c48f4b178aa23c52588cb110aaa154c6ce4b119b1e15446c64b098c4a18cc2e54b0780b2082a57dc173014d01267fe804895e7189431985c295d3020410545578e561ce42ab4ae1832a0512565c02907f62b162b88fb2956b02c41174aa58ae202d411744c7898e3c7a50dc5af14352a86266858a8b0b13442c24a3989a228e2349c3a50d252a76889900e95370fbc5174a8989be271a347c1910d1d2a0e0128f8a950301ec8494a7d820241ea2aec18f0ab929d60c8904e94e706248244a6f8b5e443a535c2af21f5) (ReplayFast.packedGroup 6 0x1c3c388866115321d5c4f284051406290c5438adf019615fc4f88abf076e29a41a88b4893e326941c5839100b62766045801c8e070f4c18089db21521c3c3828b4513e210445088a990e06276450a831d063613242ee8fad088a02f402f801c942b2afc7dc8445088e18ac0b5842293e3276c1e990a90e1e19844f287110eae0c042798405159e28544f08a03150e27c41a8857f1412144c264831f06362afa567c301066a1c0c1df83bd076e2afc18e89a500aa007255fc499092e124c85789748e0742bc11541d780d241141e990a9157e1c4c38181d706d62b0a55fd04507a6276c1fe90a90e1e1c4c3828703168a075c55f4ab1a0262a66330870513ca2d145a94a7196ae289e4f291d721512766288851308891bbe3778b9493a72b3c5a249b587a6274c85483fd0e1e2ecc4e846ff87e626d2337c51309910ea61d48ba700d2276c24b849307d610c4387866113ca2d74337832913b119be4ed849709260ea45d383eb086201a43878705168a2e74822840501e229721d4c06913b6125c249904714ba0fcc218870f0e0a3f8c822406980d20d9c03483a913b6287c33783e3168a1c1c38890aa8cdf19bc1a78b768cdf0d8c19c8b9d099a2e9c5b0843d09862e8452e8029144d0ea64ed836706c607d41a783a9142a19bc50883e30ddf2d143838711215119be26684f3087a0fbc5138bab005210044f043a983ea0d9c5044069967e07d44ff8069163e279437787031562075e24c84930aaa02641d4406983ea27fc4ed8ab10932124c2aa8099075207b40f980690dfe2a645828a3f0d4602c40eb422b8932125424b8493132a0c644bd4069804a126424981ed03e62ac454c8b050aaa0264028811f075219bc03441d783ae092c56d41d78ae2471c14a822b14f2075c13381fb14e11cfe24c84930136073c1d4873f09f9473600980daa15742a41f583d907e62e9c5ce8cd314b942a624b84930861404e24b84930e1e10c21e8c4d913ca19841e84fe387a60ff45a28b9c976f11dc80e4a31892e124c21883d307e60f6451f8a31165d2ece3828b44944f125c24983ef0616289c2184bab8932125424b896b2152261a5d0c40120252dee1f1830b1fc62d125b0cba7143e2ddc4d58b9c968b125424b856f075d298e02d801c944b016400e49db93b6473c5a249dba39a298c512832d01e2276a567c7050e1d289651289db239a03c45314a2597660c048e68a63208a0ca48ea8b61174227941fe86ef17561c0c1b5836906a228945db8b7b00b6144c5348fb9077e0edc5678499092e124c1d4808f00e64074855899aa3ab0ca45b083db13ca447c8ea51d78e2a1bc202ac05500b61baa4f2c499092e27928eac495092e02dc1d84acf8aaa2b3a8e9c40520894746060801ca15742ac00e51cda39e2d148e88a25208e2eac1b491cca3a3473c5a2836b208e2eaa39fc7030e7d473e1b38a2506ca47360fa8bb6a39715cc11651c98ca60bca8e3c29503fa075a8e2c64706213b662f684d10a4d064e0c98ed8a38714a42644af780c22bda362c5b30849041607e86c50209470604481bca37f11bc22d886ca37702147b951b589ca06f2399c5770aea18fa34bc57101721a5c88183b28d0f03548174617933a0ab449b45cda0a2196c2e68732835b037c09586871f7e1a0436086d501f60bac17481c30c2e06b28d4c5a90b4e13228d3c65913ed464e23f84a8a31316ac8c3c3191f4605cc1c845318b7e170427982831fae182c29885210db146062818fbc8bab17642ea862b10b6167476e831f1f79459e2ce885a8c13193430450ef86323fe22c8c59110b5437e2d584248e67020439950af8cae12a23ecc7d9111e1fac10c88b4a07339cc1f48e528fb340e4112821b0fb140e6441821d0fbd40de00e902f006e084281ac18f20ad0bb60c782eca05705940b6807122de43f27e0c4850c213ec6310862b0b853e3e2cf8f81859e18422b1c56306293dae32b8f7e9e1b14447eb4ef7904e20dc10d882a9b7b07340e28dbc90530ab4414494f82420494694492580c24484877801c90a7214c49282af129d3b3e41588b7055e228272fc2ad10f921364269166924708244914e098c8e190c4b348eb842e23aa3c8c7510f2133ae7278cb506b6397a66ec4d11f1d28e60128a388d2708743494cd382824692652c18923012d7e2ec8ece966b16c47e04a9d8bca42ba54dc5af1ed52a360118a9a94df195c81045b78bba40e2076c5b701d9271e2778b349257039c537490382ce3e0242bc49915191a560d386948cf30e9433c46d18b46411221ccfb108720d941b6835319a51afe1a98eaa86e338bc71483711949053e8ce814f0a5a40da356c36306a23922350c41f087a3b720a7c14f206d152e8d383ef07e234e2260c69f0dad10e621c835506ce3c3221cccdd069e33aa140d1870a8d053e7f2862520421484141862d0a6218cc0fa82590486464c128844f03da0a840a7854b0a92020c05690c91fee05fc7d1885b09e60a0421c875107561ab221cd1bb0f210a0614087510da20eae1108213085a240a140d1b50f21053e128862d048646a40f682a12326113c12b825903ea18948108521050601142f386330a96152404185450982248c86480ad1fee271c1408fa302fe16041d5885b09e60cac1969161087a053c7368e4b11f234c20a7c531153a053c0e986bf12be)))) (q (q (ReplayFast.packedGroup 6 0x276c138810d064e0ee44c484d70e0e2d144e880f1149e10245ca836906d60ea226bc4970926299c3888430821b0c0424b8493066a27540788319063a0c6c52b89890e7e10242238449067e0432138c499092e0ca41968ff916b22e645a287070dda09c418b84d720d22a120ebc4970926206418c8111878222f2075c49909261edc24b8975013a01a408881d701d641141db88cd063e0c9c39f89d5088a03c42048a5683af0444075849909261edc24b8975013a01a40eb896d076e2334190831f064e1cfc4ea80f114ae411c224805f0219075e533811181d6125c249849912ea02744ed83370662138c19081d712da044448cc3ef07d60f64599843d165d044624c849313b6027407583370662138c24b89750642075c4b68919083a04442828981117e2484149894b0442152a490c4990926171c32c894b05160fbc57841118932124c3db80eb06620cdc271849712ea027448c83c107860c840eb873f00d22484088844b12b224e44c149598932124c2828981117e187424c81550926036c8d3894b0a460a2c36cc2210db1248624c84930f6e03ac198849712ea027448c83c30642007248cc4990926027407583370662138c24b897506421edc481c73f089a0d0e088810d821a00720ebc49309321edc39f849712ea0edc207841313ce11e40eb844d22b6044400e41d78932124c23c8983089e075c24c84930f6e43920ebc49309321edc39f849712ea279c43180cf076e05541a184c903ae1604114823920f624c2075c49909261edc24b8975013a01a448180eb119a0cac59c8a0906ca0d9c5d79127143103ae4ed8069013a240c24c84930f6e125c4ba849112da207c195892101d6108420f816b02c605d407381d7089a0d0c7e540eb813a12642498903065e248424b897507821edc48c816b1eca03ac22583430a061322490c49909261edc281873e81d7125c249849912ea1edc48c8f6501d605cc0b5809d12060cbc1e083c3087a140c264804d124201ac21c851500c5248624c849312da28c44ed4919892e124c24c90df12e9240e24c84930f6e125c4ba832911ef4114466c3b71536439c210862b0b6605ac7b284c90686113245ec9a507160e4419e81730d8a1322115c16b02e6258422641bf82da0e1c226409d8932125424b8493013a06fc4ca897b04560ee6210841f02e618cc1c841bf892a125c0df88bd077226620d6c497092a26640ae8fd112b243748df81ac917b0274436c5ab0846058c7b54817a0fa0baa32dd09f05d506fe04e865120423dfc0b181bf0a7f16ac21141bf892a125c3de8817074a265c4908fbd0e01027624a8497037e027429f8999095a0a743288987079621b481080170182205c03980d100ce278229fc1bf013a0ee632b815c835b125c24a90dd10da0ac432d89970c360554291907f044223320aecfd1092e12544ac84a920424194227881710da0ac40ae8fbf0daa29cc466415d82b2442a04ec1bf1fa2126424a815902aa29e418c841d12920ee44b5809d12fe3dac32b90ff033212a41418861089e034445e828f056206b448c409d892a12640df897314f20c641dc896b1fa2252420e8307092205640aa815d0c320a743288fbd10c212a48108f7f089e202c0b3863f074a019c4be81290a7e1a247df88f70cea1b5410c809d01f20bba1dcc1bf14f20c6424c8495077225fc256c65123250ee624c81bf12e629e418c849521ba21847e88949056212b40ce880b02ca0ee420e830702b218641d2806708de25f449e865b0a760864481900511ed12b624c8319092a43744308fd11292186c0aa84ab096212b4227897d12fe148c158907f044222f253ccf6b02c6437a4b9cf6b1243126424a849702c605947718973063615141c8481f87de2ce20dfc493092a12644bd8497132a0c1c11581bf131a0eec827838b072201744ec41bf8926125424c897b04563fe44828497132a281449089db07a62ac44d083a5103e020c1c88633084a06fc82288d503560fbc53c4ab189321254249897b092e265429e918895430e2c1c68633084f05cc2134a9987160e34316816d089929c624b84931336125c2499161074a2062523c5d90899290e1c5838d0c5a42e2223c445088e18b48624a3f822641da518c4930932218c1e989e501a2036c51f4a038ca2280a50acb2506c62db2508c34f06a22cca504cb71069e2ce2501c47522e62d7a4f8c353167d27961b183e306ce0d3c1fd8b6d1412291c6698b6893a73d641c5473f8bba1784264470381060e42330d11f0625138626a8b7a87a318cc1c2842687531c0c5ce41d789c216bc264406993b601a41b2854f099a075c1a983a906d219841e88b1f16920ff41864661899a0f445ab43a983ae276c034836513a61cfc1d486608e7f0fac55841d793b601a41b281d713a61cfc1b4866093a7125c2498b2f136b0f644e984308e7f075c1d4470f80b601ca1d4c9db07521bbe1f983d9208e293a1d4c9db00d2153c26690a90e2a1c443a08757075119865ca83d90ddd075e034854f06a6276c1b284cd06d20db40eb8b25166627fc21e89ab098628c45d087150e2228fc3a0875707e60ea627a84b91541075e034836913b6153c266904506520ff44da873f158501a603483a903ae41144ed83d30cc20ff4854870f0e0a2d14381c1f5142119864ed83d30e060ca453883012152) (q (ReplayFast.packedGroup 6 0xcf4264849102da05e41c3844913f6100c19740eb835a125c24982471336179c298809d131212544ca8069074a20640418545088e100c0754545835a02742498497131214c412385b71336148c2a285e70f7e12544ca806909220cf41c2852f13621ccc26445b78926125c4cd83a51032020c29185e7092a2654034916107220cf4316852f077a2e9c201846f13c621ba2a2c493092e15141d2881906361c0a123c531013a06b4249849713121efc24a8995048e21bc2db81090d1603643be82cd02911df629e81650ee30c6c1c8468b8e7e132419e844a848f01a429881ad0926125c24a8995048e097c2378b0e8a6302740d68493092e262424a899500d211e423d899d10de14c4123c2a905620abc4ad893702261794151824705e514c603481ad013a124c24b8989092a265423c847b0a62166c437899d080e113c2c1861b02b2055430c85f70ee21a2c885812d10320d9c1b6835514be3e4c59f8b2509c60ea2298c1ad092e124c04e8989092a265423c8069080e1efc4cd83a51032020c075833d0b2646a44d282010a6106b6254877d0fa611cc25681ac8fa71df404e84970fa6262c1d2902110251f4e034853d09221f4c30b87328fa714f4258850502ca3ea434686eb06360ea23becf7f02c6059482c443f87fe10fa3adc43d087d185e0b38f7e8ac315dc2bc89e282bb044c2f282a2813b02740ae8069092e124c3be886f0f7e160c30d81550c32167c2ca91a7133a26944ad85610c2e1dcc36e875b0516233a30bc4690bed158624b84930f7e12544ca82a90ac2185a3bec49709261efc24a89950b06186c0ac81550c32167c2ca899d134a135c15482af126e15863be909482bb02740348495092e3dfc7e884a920ca40840b281670ac205742cf89988ac3027423a881d013a01a430d815902aa186424b88070fa60e94438853d1f8614142ca8560903b01a42488497103a0e944cf853d1f86141439985618dd60c6c1d48560900f160c26b82a905620abc3d589290b2a42544d2877d83ca46a47ca46ff8562135a04ec09d02e61bbe2d58fa28d1b4114197466f86ce287a2eec305117906fe315841d037d0ef61de85dc8bf31fa41d288da8a6312441de85310c7e11042eecb3306ca2e9a298c9af06ca26c2075c6eb067e14f48be80ea89af11b486087ce877b0d8c1b48b3e864715141918390813b01a404e822b077a15e421fc31907710ef631983d306323b721d4c3050cdd027604e822b86320e42088cb3f07ae0fa45ce843d174d0276034809d0af218cc7fe89a4821b0cfc075cb77069e2cfa04ec6330772108c1c2822a80d3276c04e806902220ea47bf8165021a0ef4075905c877b043403483a91efe059c0b28163013a12a42399021022212441de877d03ae10fc31989a50782108a21fc73f0c7e1bac2d7833d09910ef6086806907523dfc0b2809d095211cc23a844f20ca04447e883a509ae14c41de843f132514c621f895489af21a421fc3191f850ef630d81590c320ac4033910b127a1a2c3b885f90a423e148779128821b01a404e83a9095211cc23a844f20ca40847e8849902b21864086894512e2217440382b100ce24f410f88b8821b01a41d48f7f02c6044486f810d13b6027403483a909520ef47bf816702c60584088849106063b8c39f844d0782107429d863e821b01a41d48f7f02ce058c04e84a908ea044424885ab21be170c436843f0c7e45f419389db013a01a41d484a9021a0ef621e86ef12310ea632b8068867f0d4c1b28b2484e31894311918683af12fc19188bc822301a432b80691fa2027430d849902b2055430c849709524084832844f08ea11cc0888969128e25e4404885f074a0ac406889770d1a141429090a2822301a404e84a908e6408424b811110260e944c5853d0a0a15a2088c0691efe059404e84a908ea276c53389190dd6150429e852f021b27944f88b2481d7299c48c4069813a01a44ed80eb021a044440f891904e20c1c19f831b0e7e075c37589a50632125c249853d133618943198919071e24042e388cf138e085c2a58497092614f44cd8901119e085c31d849102aa3e841498253123a256c54e81ab0a62185c53b41d783ae03ac043833f04e20c1c18e91d083af02740758271060e020c0eb8111067e276c034810d103e0cac37f809b0a950cfe07589db013a0434088891907160e34319853d02e63e8c538427193b602740868111123203ac54c89db013a0434088891901d60c0c18e831b1205044608680eb013a125c249811104e20c0c18c831d0636262439f840f082606fc227847908f6033c4ce886f07520cfc87243a9892e124c0aa8a3f0dd624dc31989a51f1641ea138c11101d6027424b849307722624138833f142509c604e80eb021a0cc4249849707721efc20983a90bba09c41c88fc30c66266c2c083a5017e42ec40c43a9934a0e44138c08301160132088c10d01d60274248849709260c1c1388331022226241df83bd134a0e2c1c8833f088605940bc8fca84e30c1c08680eb013a01a424b849306320c6c4c483bd134a132419e86eb0106075c504832b119e011c4e4834f13850436075809d092e124c1808a67021a09c418c831d13120efc1de801d134a0cfc04386ea84e30c0424b8493022226241df83bd07fa26945218391067e2762086c497092603ac034809d14ce) (ReplayFast.packedGroup 6 0x2ca2130c1f31605095608c81fd152d06fe184876d06ce0d8c67d415ba0860fc41ed8f1a82b3253c63a8123194d05565c38155081a450450b836d175105565b7815517520d4c5c3415583ea2e1c1aa8a1682230e848e2410d8b56107a07dc593099102760ca8071029501ae8158ff680d301a403585e9022101ae0358fd1013a01a42c1861b093212540ac81550c3203ec4a48111021a25fc0df8f6a821b02740348603021a3f240ad41bf833221840ce880b089e0ac403380ea822342bc03540fb80d62edc04e8499092e03ec7b5816302223b8c42f41119dc601ac1238fd1013a01a42c1861b093205640aa8619092e251c4bc86ff12d211cc55f40fb80d62edc1238fd1013a01a430d849902b2055430c849701f615dc2bc8111128e217c0df8473064506fe4bc89690b061bfa088c0690af221b403540fb892e18640aa81590932186c034809d00d603ec1838f6b02c2091c39f84c9022211cc0df83bc848f194423a84a88223125c30c815502b2126430d8069013a01ac07d8f6b02ce3f442c184910cae12a421e8111021a143c31f85ab12d2251c37f8978822301ac32b8199033a059c04e84990922125c42f87d10b560e9431f853910c903ee7b5819902c23f442c180fb022211cc4368969128e25e437f885e8223112431084a881f711d47c1406b8932124c04e806900d6125c4ba8111063e091c19382610932124c4b688630f6e12544bd85830c3605640aa86190b7e03ec2bc84c904aa167c4c140fb892e124c24c89751f12246c07d8af107ae2be2130c59b092612643db84c9092e25d424a897b076e3e2448d873f01f60edc24885ab0b7e024c4d6816b1f0e145c226424780d2168403485950932124c04e896d092e25d42d58111063e01ac43187b7092a25ec03485830c3612440ac81550c32132406882471352295c12a89831fb6175c28789810a9e297212ac4d705520abc49881e52129091e4b688630b06167c12d89830b96135c32c82b11295056e138866f167d0446249809d09321edc24b8975092a25ec47b809d09321254249897b0f6e01ac19785030e7e125c4ba8a05123601a407d85ab0932124c431849712ea12544bd8491084a439c0b1817302ea25b406885bf1f0e40ec51b40fb851222fa035c4970926126404e897500d612fc18f80fa80d701ac13084990926027424a897b048e11f44c1847b12da113c08487b7092e25d403485830c36186439f84c90af215d45518f8908463ee47bd891b02c609c47cc85f3022224c43b9852f0dba056c4a582c7211d056e0aa8619050e0ab4175406b8926027424c8261092a25ec123847d1306113c03485830c3a186c30c84c3234e252c07d806b066e13cc2828981117e148c11085f30e96156207dc4990926027424a897b048e11ec8d3894b092e25d42d582610c3a0554350832f140a0cfc27985051236260445f82870db101ae022849909260274034849512f6091c23e847b234e252c4c1896d089e125c4ba85830c3605540ad8619064201ac1b285f30ede1a0445f828b07e203ea035c49909260274034849512f6469c4a5849712ea16ac2f08261092226bc035880d074a260429c86550c7d01ae4d78499092a124c4bd81090f6e125c4ba8195117e0a2c578825b04aa2b8403580a31f8909c61b6836513fd091e12382618932124c04e87b7092e25d424a897b208a279c466831f0e7d091e034809d09321254249897b0ac204243db849712ea186c0ac81550c32091c1de81bf0b6609c41308f5d1dc509c60a68271057624c2138c5210b06051c0a689d7032e0aa4302894b130617d43b487730d861b7414d82eb04520a0c143827d1235091e034809d09321254249897b0ac2042424c8493013a1edc24a897b077a28440df84bd1f7228520dfc73f0752112a075d0c30bed027604e8271092e06fc24987bf048e03ac04e86250caa266c1d28819010641aa1c4c19b05e1091e04e8247092a125c24986571329091e138809c835b067425540eb813a195c24981ad092a0274311862500d215e424b80eb132906b60348579013a18843118497092606b422489e302d6091c1c48423131221bc2358b9507b60f5c5298f6d16650e2604e862100d215e40d683238892058425542478b3601a20d6c0690b36027403485ff0c4206b40df8655092e124c4cd899d131215e42618aa70a5e148c088844c83af019c49e41bf8cae0272088c111173a3db41ed8a5c835b027403485790c4a188c075c319084e0e4204ec06901d606b42bc809d06322a8204ec09d048e1d6c07541ad81d602740df8491035906fe18383050606274a0d6c9a503ae22f439f84c9067a1bac0bc81bf0c7d027612380eb035a02740348495092610fc4c6424781d60c640758069048e15e41dc4247892a06b424982470f8a03ac04e898d134a0e440b9832300d20ee4362840307520ef2191c1ad0926125412387c501d601a41918aa1071615e44d24323863203aa123c0eb048e0c64521424781d601a4248824702f20e241c387330bb9091e07582470c5a08aa123c0eb06460c140348491048e0c641c888ff08861a2a123c579089205ac0b783d10e6503ae0d6809d00d2125424b8493132a1efc4c4853101d626742cb85d9134a431c19e84c90ee2124c24b81ad0f7e02744c4806901d626742cb8495132a14c42ec89a5218e))) (q (q (ReplayFast.packedGroup 6 0x40c0d586190756187432e869103820d946ed465d84ae094412183651de2363474885ed005215c44ef43ab8c3a0eac6e781c11d66095c12882431af23b7c74485ed0d6a0a5470083b903d6336a30ec61d09a613441d5461d9e46378c19181c104b21a0230cc1030652071430c84cb099e374230cc103038a18640e6832b065218741d5865d0d360d946ef469b8206073419583290c3218741d582590d2119766e082591bcd18760e281cd0c3a37446e08257048634345658db68c3b07140e6861d0d220d9412b8dc71a1217b447c461d838a36f46e68dc504ae090c1b685ed1a0e36c464886b5052a07ac6d14619839a040c194832b04a21a446de448b86a63c2a0d5c1ab07de06ac2458dcf2052095c6de448b83820714759825707e635e20d5c1ab07570eac0e081c51d66096479243ab9b9e374c12c8dbc835706ac1f883d1039a0eac6e182571a1d0eae13182591a0506ae0e081c50915040e194832b02060eac0fa81ab038207142458eb304ae09646bc83f31e49122e24583ef0c3209641f88d588c330fc46cf448b84ae098c34d41ab8356373c1f883ef07a3342c1318de4835707340d5825704b240a464d83671ba50eae0f681f303ea122c0e681c51b9a36fc12b83f11a11040e194832b03da07cc0fa8103091607340e28dcd1b7e325401382590486377c5628db2820700e419583d10206186432a8568835719746de4103807207cc0f6861d0d8a0cac1e186e903ea00e419481f303da18740d581c507a21b143528a5104ae0964121810314de0a7c3c886d91b46341c6e28db119220eac08f829510911b660e2836718e2326c646802915891b16026866185260e221e8c03903da18740d581c503ea0ca4330851307a20d9c1aa8dca8cc307d40f680390cc20f068648a510781198601c804c8c3b0c0c1068781041617d43199163078a40ba245cf1319e2376c7788e0d03823b0c12b8259048636347a18e91023e471c7f88722835706ac194832b03ea122c0e0861c8917198475943c391e223b410b8954835707cc0fa82570206090c12c81ed06520cac01c804d14a20a7c53783c30526084c10b828f091624b448a81ab1b4a372414a8db48917195486d85688787090c0f981ed03ea294414f825904ae0f0c20a88fd094a3be41498840878707d452890c90486096412b81ed06061b141e1801d21fa018c28983c10db214b420ec48f091a10f420943c3819a1d2c36c841d078a0f0c1dd852b09151d2e29686ffa1d2123a36cc791075610b447746c583ea07cc18190531fca3f7c0cd82010c4202b487e86b1a2b612322fac4c30be91aae0f690548d4b1d8435586a48cbb19740e28dbf06ce323a355c2150426200a352c7f5043e23ca350c2c31fe916be041807d06910f06181831f063213242d783c5084643f400e83c1227e018a1e2c303063e039c1e2469b87de3b4a1e2c423078a132232ec65d1d851a4634083651d8607146df46819da207146e0466f80de43d2298c2c10a61003614a800d03b5040e01c830302062b84026434186821baa336c30309de19ac4e3861b03be07847b18b35099119860fa865d86ce331230ecdcf06ce325a30dc9c70cd61e047c690308c3314f48b146059cda0fbc72545ff8102084222bc18708ae0c422fbc3190e0517d60f08f10880f101c1b9836d1d0d0a6e14d903087ff0ffc2db45f383fa223a2f0c34b0bba2bfa220c51908820d2a2eecaf70f020d1a2ebc1bd1ff600ec7b94407880e0db41ba8e8f208e3502203c36d080e3a2c19485d381e23072203d04507a60db42e983fd080e175c74680b70ade1364268841907661c1c38286630eaa2c522ebc0f11d220cb460e4407a08a174c203836d1d25174e1b683751d1d0ec601784190cc20ec22dbc579087a0f3a2cbc0fd055e04b2098c45f02610e7e1cf87ed044a22da1cfc221044620121c0c1fd1475054e112839f20ad040619d85d3020229f421d871b02a61bec1c04593882a28ac2094577856e27ca2bac2d901be1a422b0c16b054510ee18890a50875156616082f28a8b196429cc29305e514c632e82f289af177c82444918746336223ec2c92391111e0cd90f2887f16b42e544279d5e46aa1dec3bd19fe337c1b28cf487b702e48e543d1992232541a78c92877b0ef41b383731e890ef6793836d1e2d0ee61dc836706e63d021dccf2306da3c4a1d4c51306950cfe19f8cbf19860d3c660433f867e3ab41aa8eaa867f0d9c6ea432389a6133c26a8f4e858f45bc00e42bb898a14ba14dcf890cd509c650289c701d9098617080e5198e09562d6827c844f08cc13c401f844e007c1698ad913fa2abc14d8255152e0b7c17181f116060a544404227803e0b4c56c89fd155e0a6c12a8a9704c22cf408c863105be18a417181c115de07c45818259052a2d0c30585ed11d1007e14d8261155e046403281f9003e07041288aee803f0a6c54b8261167a2abc12a8a3b0d5619b40328119044e270400f802d2245089e14d8a9704c22cf4557825514761a9434d811917362c74358832b166e1544138822685370b8c16f91211646098459e81eb06c227f2130c26105522abc0b3816f05c60b740f681f5152e09544fe829b15b2092c51e8145023e20f4173824315dd0a6e4fe82a902320b7c0b3816f05c20b8c14a88e104d22bbc12b8a3d028a047c41d42718132) (ReplayFast.packedGroup 6 0xc04183873b8b42103a36cc62105ed1b16182830717691a463bd83990d211ad603385968d37139c3d6469988421eaa348c77b00320c1414e8a030f0601cc3d6806720b511de23b84e68d030abc886467fa0222502300c54906060c1404683928ad316ac7fe44eb8a7a0e2a273c109219d0e0e18083050ecd0d0621683410b561ee21a0c42d1ffa1ee218cc08d1ea90b1e118825485230a4417942c3832e0b0c0a4424f8742148c2ad423d844a22ca0f1c6010bfa18fa087c10f03c506fe1b9835b16e906ae23381871fa5068e32b85ca8207118c23088ca80030004195865501db15a431985c304b22c22000c001065603b4295919f060646a2076c039049e03b433f804c81db14e4127810300021f64076850f09ce06fa076c24f020614e43ec8039060603b40ca80711fee294403e82c681db14e412781030fb229bc3c886810c8606341878ef708ce03b445a88830a6a06ac457831911560e6c1c140ed849e040c3ec80390606068c1418287236e16b413f80ed09d608f47b183410649068e15887d914de1e442338193085a068c18c834c8d03224446f821b116d14e632c82c10a7119fe00081ed15d113ae18184eb04fe45b483c423d84f609fc11e90c88cdb209410f8966849f00e4127804c8cbb08843ff461d843e258a29fc547099214547b943c1859a0532127c03900020c0c4e385b70a7e093c00e90bf03be15241e090308c330a3c2e445f38c421602127c001138e1aac4e380010b6e18cc2a4824e8a7f19ac4e38039060641d4072853e8bc316b488045cf8c9a172a2dbc50f0a2a415229fc03909de3f6400b808105c6029442280c50bc20e3c14d44f987420e941cb880c89ef454c245884f0562250a245c2ab1cbd0f46866914707a110ee0b286251ee50ffe1ac8eba87a33dec10643c78cae41921dec42f13350ee61dd80e781ce14fa1d5d121056e24921a0c0870681002e0058555162d002e78985531e450006195856500020eac01c85c90dd20934336810300150eae19580010b920cac0008b6304c603cc588400180720004026417f902a05fc46441d9a19a3dea0bfc21f12a903261118225115900060bf800109de09d406481d9070309440fc41d98002248c0bf866b04ee00e418181e1217e0764127c3c5206107660bf80390002248c18190bf1f9a13bc13a80c914a207841c781d909920f1c3a641d984ae0332064c03909de3f6404082e30606029489c817d003a032414d81eb0f0100060bf8081007200041088f750c66150c1e2916282ff0cac2b28039138e040c000804d052605fc0dfc1a3035729bc216879083472344444821b115d05fe2b280e714de1e4429f83bb16aa10bc456821b110d01766be83eb1aed013e1f883ef1b41000602e804f06ca0002005c04d14de2d52000c17f00ba1544081804f099e13f4000873b0d321a8c1818039003a0ca41eb83f1034606ac02c81bf0016098c68d41bf84c634220d5c43906e61db41ff8cec8347013c0bf805d0aa2040c26784fd00020fbc39d86990d460ca46ef800b1c22068c1de40018e861b9c39d869900ba0c0c01c801d02fe013c267810306e60c2c1ac81ab1f4e3394000806103fa327a0d5c3030072007453180591bae38140fe800080bb0c0c01c801d02fe013c267810300ba377426d84f90e761d0c35186e70356133c679802706b60c2c79981bf07a60f5c1f78f3b0b6e3d120d5ca6300b23ccc1278e0e80bb0c0c01c804f00ba0d9c64c8a63069e376202ec17f0aaa0c0c01c801d009e0cac2b2810306520d9c02e8a6300b22c1c2aa834f0be6381a02ec43900c20174650820b0be5013e19480390606013c0d58e030346122c00e41ab8652013c6e881fd02fe3c542aa832b0aca040c01c8303003a0ee444741a380720c0c512400b83fa142c0d1800b03b1013e0bf81030aa2132c0d584db09ee1cec351832900720c0c00e804f0702298c02c8f6f07a20d4c21d83aa87a33c141278dfe8703154426584db09ee1cec35183d119aa0e042458dfe87a3013c1e8848b80c210e21e8c5510996136c27b873b0d460f441b68c9d087707f40ec43d18a160db464e41ab865200e41818dcd06a6372c53181aa875700e41818a63003a01646fe41ab86da32420bfc329065605fc1d581ab00b60f447a08f1306b23cc21e8c05b07a2122c79143d180b60f4c1f883e907de0f442458d9c87a3036c0a082631e990eae01c8303003905fe01c8303003a0ee41818039003a0ca41e8861906560eac1818039003a15940818bb9009a43f483a8ff7219229440568063104e05fc0cd819d0672220c3c88649085a222418c85ab110a459c049839b1122222c23380ff0b9e10ea30cc32b07560c0c01c801d02060ca41dc83d11772221a1e8c06100b210e21dcd02f03be082a0d5c3b9035633f21d5c3ab060600e400e832b0aca040c19483d10c3206ae1dc81ab19e1186602c8b0700b6223c52a848b86ca122a1e8c5651e82378c3f5809919fa016458385f31c290eae181803906560ca41d59075077233f21d5c30300720074195856502060ca483a843900c241044478a5503570ee41b28cda8207040c194832b0356186430e83ab1e46378c0e0868104ae096412882431b3a3d3c77e8e97005219fa1d5c32902060cac30c83ab0cba0f441b28f4304b23b0a1e8c1c101e60f4232ec32b0652)) (q (ReplayFast.packedGroup 6 0x3cd420c8f2888a30e6c19785050f8110de78384191e01106e1808303060a0c1c3e28a3f08f21e943e482af05b6106c1ad8edb08323b5a214c303060a10a48b0877e885329d435587c088370c0c1838cc908323332207c7b5073b027c33f43838f82414c3bf42db86060c141838ee508323ba215fc33b05b62a0429b807b0df2215c38c841b086d0aee0c380ff092a0c04183842d0b3a0e5420980cf0576040403b879505262a0403d85e10dfa15d43ce42bb872a0cec0c380ff0c960c443f887250d0a019c37b87a30efe42440a790730f290a7619d8f9682570c14183902702561e8c51f87bc8257061407f812a840b10b43e2415b89aa15c41ed86bd0ebe44d2096c0b900a70a5411786a700a504a63dd85e10f3d049e0a79054820f196417940f7846209ec13c862b0ac1038e31586210b8d03763269092813b18ac305407780ee027404fc303060a458204ec09d0f5a03dc3d9839d02d61b1423c87a9013e1ebc181830708521a6204ec09f21f61e9c3d7807701ee1ecc080879308a60cec5408f610df21bdc3d087190e4a038c3c182bf020e027424280dd0f51038e3a4861508ad037618083051e0a0c1c1eb8f2c813f01dc07b90ad0f6501de07b87b300ee1ebc04f8019053a01ca03bc0f70f6601dc36287ad013e019408082bb0f621e4c3bd84530d1d01de04f806505761ec43bd81010f26113c03b868f0f5d027e3bd80f70f66056c3d7809f01ba120c1c140dd82020aec3bc8301060a423204fc0f70f66056c3d781290f5a040415d8779060a0c1c04f8cad086a32c204fc15b0f5e01dc08082bb0ef232ca03bc0f70f6604a43d6849502020aec3bc87b10f261dec03b82db089e120c23f87830f520e940c180ff013e049c338867301ba1abc38b8fbf0f560814096876b01c6075415487a1203e1e6a0adc2bb0f621dec080879302b6113c347877b01ee1ecc183840f0f5a29641c1440f8ef6103c21981010f260aec3d8877b089e3f8439286af040a075425180f70f6612243348f670f41103e07b87b3090a0e0e033878282b70aec3d880f70f660c0418386c507061eb4290815b08a21ea42ce840e85770aec2cb439d860a0c1c52342bb8ef612bc3d7839d08aa113c15d80f70f66193c08087930a5a13143d68f610f42176c15e859f0c15131607b87b30a5a040400c84c506020c141838a3f08f2079c3d481f90c0e09743bb44af81ee1ecc35586910f4d115615d80f70f6614b41c142bb81ee1ecc3bd801900e60b4429682bb0f5212141d3c5a30c210aee07b87b30a5a04043c98301060e3e3c2cf81410f16085473740f7860a0c1c275878301ee1ebc27382bb154611ec315855b0f510aee1d384af05761484180830508710e9e3d683a708aa03dc3d7864302021e4c3bd819106221c9437b854d15021e9a2a6c6ab0a9a0aea273c2bb09ce115607b87af09d61e0c22784550d350e9e07b87af06060c141ce877b22c243ea1cec3a7073a1ec42cbc6ab0f4d153629187b089cf148407b87af09d61e0c080879309ce0e0c3d68065095e1dec347854d0f61156e214875a8a9b0c1435590f70f4d0aee15d87b108ef0c041818505065d0aee07b87af0576113c0ad847702021e4c29a854d031a1e242ad44af89d601c43c142bb8a9a03dc3d784eb0f06179c27387ad08aa056c15d8071070511de1818305073618020adc1010f2614d42a6877b0ef206441d3855a81ef03dc275878308ee1eb42f3815b0f620aec29184af0f621904080879306020c0c182843922c201943bd87790cf112be15d87b1060a438c3d3415b89d642dc3c140f789d61e0c0cc84b109d61e0c25784810bce1ec415d85230f5213ac3c18301060a0c1c0ad8f490282096c07b8bac895f13ac3c184770f5a116c0cc85e706060c1425790810c4a1ec415d838b0a463cac3d38f3d06fa3cda06ec0dd0e9513ae2f385cd057613ac2cb90b10ef5165e183830509d6179c2e682bb0d561e9c3638a3f0f4204043c9807b08de060c03383990d6a1a2433a809f042a1e2a275c5e70b9a0aec181830509d6165a2e6c3030b9a1bec2cb869314be1ec22cbc7af030e190c23781010f260c1418387a721f60c4439287270dee3efc39b8a8121221eb451f87a10b2e0d8434046fb8b9a1ebc0c3864308de045c2f3801906020c14183877b00e60e8c3b38311091a1c9c51f8fbf0d6a1e82349c1010f260c0c182869322c21dea363c7ad08de04043c9833b1f2e1c6c37d8a8107320e5c3bd90b10f61173608b801906020c142e687b1087242c403946ab86060c142754601a2c21e9a2e6c1010f261a4c537877a8203180433f876102023f9c3d387830f6617343d886ab0d8e1e842e88523072e06ac53787ae8d8f1aac080867f0ec23f9c3d985cd0f6218043d38783060a0c1c51f905f0f591aae33f876102023f9c3d9878301020aa415787a120e60774105862d054208c400a45cd8ec219fc0808fe70f0617343d7905103aa1ecc35586c7202a1e82355c67f1fce173430090fa820319fc7f381010cfe053c35541018cfe42b4080412988ea1b12080c7af0c021e9c1ca87610f06119433f87690f4203f40c38301060a426c21c87b100ca14cc323811102021c9c3d68fbf0d8a11e409487a88ed3053c8394761a0da19fa3adcffd0f5509de13b81bc8e9b10b42b487b48e970c0c18384208e87) (ReplayFast.packedGroup 6 0x282a1a2c75b094212743a883450ace1d9a3b4cb2706c62d9a2b3c6390c4e07d42b3476795aa282a3adc4a1093a1d441a2875b0e851d860fa8a008eb70d7c1a881f5141d1d4625e84c30d121d223a6c49b093e127421a84191332118c4ca474b8ade15c4598914315b91d2639f87438e860da41ae8b668e872de41a88b8e8e7f12742508fc90e7e28841b58b8e8e7f0da41ba8a0e8e771c7c2e347338a8e1ab21cdc42d07362b1a38fc59509911c6e2b884d10bda142c2c687550d4602c400647198b56171a37ec657220d1ad60c1846f0d691bee7af829c8df3140c26446d98226179415b90848d8f022c00e46c58706129a15cc06f0c2904b615c812c81270edc0498479212d054607f82b11faa054438f80f320451abe357910082a303fc7ea815117151abe8b3859d1fae19fc4834049805e026c02489b28087139427180430039146e2ec860a89fb190429190d889f71004801424f88c6093a0a6c2d1029912ce27285bd1f0e1ccc28d84c8875713f425984fa802b00541d5453f802a14fa356c01521a117d600a85f48d5700548e840fb802a03ea345c0150d151a9e00a873e868700541a1469b802a40da34cc01520551a4e00a91808bab00542ea4691802a46a2343c0150d0d1a3e00a90788d1300548e14685802a2692054c015015119fe00a8a888cf3005485f4673802a43f2338c01521e1151e00a85468cd3005483a453b802a14ea32fc0151e21197600a8ffe8c2700543094653802a3f6a323c0151f7918f600a8f628c2b00547b2401d802a0072264c0150991181e52880628c0702d42b8869488a30da4228429d88b60a72300c2bd21110b1e2ec8f0885230a3c16342278cb20a42072c0e5044d16462d385908bc3192c704406980d2292a2e6c0691575168e0348b2a8b2f01a44e6457380d22e222b4c069170915860348a7e8ab301a457a455780d2283229bc069171914b60348b6489e301a45c044eb80d22e42273c069169d131e00a902e898b12fc88744af83021f3a241c5b1098d11fe0459170807b1e0401e447780d22c3222bc3d3079d11561af8f3288a30d741ba8ce48033063c00c44379f7e1b5417444298bb2183220dc29f02c21b641504281802a0a02207c1d915d101ae00a806a87ab15248a3439d89ca402a1c1c0150b3a18ac8c0885a868305043874307805e13740e1869c860b16a4278430386061ab472e834f1c990c0e72c8e6706ae392a180cbdd184e15cc631415982b240b20bfc6a50fb103260bf80c90cba1f8a17ac59f090d0b6e32a8a6c857f19642ac42bb8c5a183213fc5ad04fd08c67fa838900e5081e4d38eed1dc20d5c77d420580e607e20c3cd9107c635ca0a9c7050eaa468a0a1c19500e21ce2096c23104c904ae1579024813f18f43aa4077853e0a840b0862105e900562b48014803708843ba40198a66054a00ac015003201dc3df901d002a0c04183873b00ee1e1400a801b06020c1c3dc80db01a23d4c6bb83d51ae901de00a8743215e131200cc0150e86106a00ac569025610b42b4812b028610ac00a801900ee12bc0394077828615a409584770f8e131400a844f013e061c1cb807109ce060410385230f923f9423c8077040a03fc19d82bf059e053c3cb82db20e604b2103c1430ad204ac00a807109ce06042628065089e0c141838207147e11e43d287c90c8241ba103c1430ad204ac00a8205067607d422a41878e9a1eda0a1c015003229bc1e38072825b46643c3412b825601dc0a182c9025601dc0a18653025a005400c8fdf00e5050e0968143025601dc00a8065040e0aec04783830f7e1f0c3218785030e113c1828307091a148c51f906f0f450aee09691750029081e09582c100ed050e096812b00ee005400c865f204201ca096c12d002a04f40a08143025601dc3df841b20360c04181865905ea16fc197412b840e120c095420780360c0418382070f860aec3df847f0f72036c27542bb840e1f0c3c28015089e006420d847900e61ef4167809f05761ed2103c78503160054032844f06020c0c18382b1040e1efc20d84290b421ed420980cf08a22dca103c015003229bc039412d890204ae29687b8814315cc0964015802a10b400a84a30ad20d0424184370b420c1c180841304ae1724067839d089e14143c687c1014214dc3e14101851608848ca40a1830e028414582b1025645a2050c647030e040403b840f0f2a19841cd877f0142081a21bc4e70f090d0600a842f0681106e25184c5085e1ee21cec01506020c1c12f825d20361ddc1a0412981060e4a00ac55708ae0f4c00a84af0f0d00562ab84570ad21efc21b801503e6045c20d8433091900562ab84570ad21efc1e98301060a0c1c23c87c5086e180c2098257025246742f085c9073a005428287b70f1e07b4106833b08fa0a243a88e2a8aaf115c2ab455b8842188c5cb4557898a15a43df443786020c0c183855b0aae10dc1b0856119ad156e18183070ab611541ad8cf70832338a2b0c41919a110de1808303060a0c1c21b455786e60d642ab455b86020c0c1838f1b08323c0a2abc303060a0c1c670841919cd15361cd85330aad04ae84f812a8a6f113c23f84790f7e1ef415d840e8a5b10bc1e387be89d7167c3bb44e7885a1e1a262c42b085a1eea257c7bb090703642d0901a88ab0c0c182830708a9115e537867e88ab))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc07c8bd28ee716d413e47718a3e13221e2ca1b078a24aa3b7c5e30bbe1be23b6c6330c4a171a3b5c0d700391da631587688b871a442e147698a3e16d23b3c69105b5029e0b38179014d1d861af81b683df0b8c1068f73007607ba3adc03b03791d4614387da8e9b0a1c44f474b80020cba0f7c1ef03790fde1fb82f68e930bdc1fd8f468e870a9c39fc951085a254a153c42f0856256a11fc23f054e178c264473d81f203cc5f043e587ca0fec67c472d98fa32241f18c8287db0fc41f983ed1e4116d62da85b109911c761d0871c8e4714640bd471d87462c6a380c51509911abe31986250d5d1b8e32386208c5f03e431746af8a861cea343cff301a5196e8308ae08ca73dec21c463f8c7e332a2e7c6210c56173a02fc05f163118fe04c8095186d18e60b681650d0e051213bc4ed04ed18d637490448c5f03cc5eb4627a31630a2310c59f0c271934305458b8c5618842e24567827a04dc0b443ab951a0eac37145638d2205f20cdc19b0159155601684db22611506348913c89c717ac2f88e4489b3396c72a8dab02923872259c16702f202b2222c6a7088912ae2f885ef1e8912862508d5507fa355a250c409080a3b22210c6150841127e07d8030893b088410b88f489371a9c2254435815a29440668672881b042c00e44038eae0eae33183aa87bf12ac254816322110f766548e4b06aa39221ebcfb7232e39841a78e50875b42548bb435f807e00ec0b4435782da3f1c7ad854107210d161218e8304b23bfc2b882571ada0d148cd8ee0868b095c6b682591dfe0ca41968ee71de63bf426c84cd150e1d5c3318f5709e90c962668f68862f135481f42fd87f61c8c3968a2e85ef0bdc17e8d9707ea35d217ec3dd07be35f217bcd931b350bd61a483470a321122003c00721690bbe00384b28587001c35741e3800e078a130c00704c109ce0038f0c818b001c06241ef800e401a0c9c0070c2506160038fd682fb001c32940bb800e02ea0bdc0070c7d05a6003817c81d703f42e880ea82ab0614155865b204d051e0a388c7085a230a0a3c42f236500c634885c680371334161858a800f00c4003836506ce0d3c00d856716f1006e018800706ce0d948a0840d1441001e0a3801b08322e0c018800702aa2144516914317262b945658a4c828f2d440a380011579006e018801b02d22d9c8a0840d171e0dcc507401b800e189c24d849f0c6a12844ba842f12d216842e382db05060a4c4bb88bb0036251a0b8c2b1032505a601883590676127c24e849b132a001c3138635085e06344c385a10b860b6c279854d132d00c60188147065a189c0f79150806300c40f78147008a189c24d8635094205a42e385c305b60a4c14184f3130222fc4a586490316088417786d70d3e074a0b4cb2d03de051c313816916421c748a7416986fa2c9c8a0840d16820db45004031965a0e540a3862703de18d42e1832b1642171c1398b470e9605ec0b48171051e0a4c1ce8a7b00621bc439a858b09a22d0412b825103ea051455980ad062d09ce003815504e60bd45a38a6507ae28b45d142f584e6001c0aa83ef07b229045168b30828f18d40a3862703de171a161c73d0ead07be2d0800702aa126c24e82f4834b15bc17e4147828e189c31a82590b85051e12881710486096412b828302f605a414982f7034a051c0a280a705860c5c2a581ee862f001c0aa86390c5e05ec24d849d03da3dcc0bf870109190b0e12c82510526095c12182f7034a051c0038155093a05a40b881450936189c31783ac828f001c0aa862f0c4e126c24e81f50c16051c1e98486828f18e40bd81eb03ea001c0aa862f093612742508fc9091a147c8aa863505b61be40a3856d05850bde00381550c7218bc31a82f703ea07ac822840d07fa147c18ac5810df10bde00381550c5e126c0b481710c6a12740a282f7208a0ff424685810a561be217bc00702aa18bc313849b093a0eb20f7c2f7062a07bc07889dc862b15c451980f113790bde0d282f7062a03c452043159f6603c40f742f7938a3ecc4ee42c395663ecc5684049839e01220f7ca6504ae2c020d2c1a50052008c4db41a5948200844e2417789c60c920a4c4190243048488f911a828f18e40bd817f03d63dca090c419062d002606c82c2800f048400487690012001c09083450936127c2508327065a2d2c4e58b67094a03c452491d316d610644ba8397133500261ab8351000e00241968b2c80130d5c1ae835f00121d845a040098242001c3a1835f06a2283c1938b5100120d14227863902f605a40578f73028e0d4455e835f141e113c313849b02d205c424e852b03ee1d3417b8b830fe645240a48876828f4114317852f03ee129a004c35f06a204843a181ef141d001e090800906a20d5c5968749024200241af8351062a001c0bb8a0f16a20ca418a89cf157a07bc54f81fd034a2c4a003c12100120d443138635208a0f4c2e18563000e45345c18435016e106451a83168243450439f40098ed20d140bd8627093605a400484bd09861d0c5b3836b141612940fb82f7156e14fc3c84009862a00245b38555156d00261a2844f0c5e189c24d849f0012272c194874316ce2d2c1b584a5208a14bc505899b03ee1064306840316d500261a2800700121d0c022844f02f605a40b881f5156e282c0538147012a04843ea456783ea) (q (ReplayFast.packedGroup 6 0x10e6121825704b201ec194832d0d1a2a2c0268033202e07b40f983d301da20a457987f5072208042978507081e107432b84a9237213641aa8c8b1956328c0a48cb0883b13e458d835b22fd103e3018e6882bf247c0af835b127e03f443c435b872a46b219fc28f222209dc2db84c0857f27d41b98afc850f15445ad424789021fea0bec8a10436220208dc64d0c1901ee03d817d057d01ee14382470096046c000807b02fa2944864801500d607e43e9825f04ba0b3c537800101da20a420e84150ffd0a1e03d8438848f046c000807b01da1ed4207817e82371f0403dc0ed03da091c40387d1100a012c00081f302fa12cc03587030ea629bc3c8914b099e01ec2898201227e1a4432687a080f7119424980ed067e181c420820f06b607045ad8819050e044444188950e6207f403d8575193e046c6fd44d79dde33bc08f8d8a848f05f407683dd0402091c7da804d163200e4019919d0721103e7fc8652802b3dec3818ff90c5a00521cec28716b500c63268030842f0f4440f417d852605f20f3c3d1070214740f3815d15ed05f60be80ed042e0944000828f065e10e4281839d0ac60e042078a5109ad05f60768217100e2014076880700020cbc25985bb0a0609cc0be852e8ac705fc7fc8562842f03b410b82470f81158e7bd8380848f201412343a98e5e05ea123c4b307ba144c10087f50a06158a10bc7c10486095c12882590506013401980350072405c7da80ed008a152c86f821709e60f741d485930402091c0e9421795e6085c1c985130bf6080225cc52b0b6a12e23a9c7cf0f92088477b44cf8f220d3459d87c7072a1d4a1adc7ab192a0d6c6eb44b9829e078a10bc2170a9607b458c84b9099d210e73b8e410e3637ca3a6c74d0f3506c60f081b0908316b4338483d94de1cfa419ce331c5a38c44198e268e7f0a9c39f483b96760a2c1a641478e860a2c0a342a787a60a9c0a38221077b10ac1de48018446200239fc95d0e7e08840a343c3878646ba419c54f09ed20a62d590df21da43247da481f95ee057489047cf8f9e21620cdc673033520762a78d311cda0fcc3f1428784360a1c43f4819912e0a1c4554817902e22da156c2ad1149205e10d88908f27243c3c94815915a232c158882e90271ba434647f38fe640e2405c17f0a8e1a6e7da900d0d3605fa403c1ed0f69200611088008f6b1ed40bf4805829e45f23ffc791028e10bc1e147f79c6e39146948acb1c311fd629585c38c9a170a1cdc39b109913068cf852e83a7051c39f895d03a6062c26091908fe70fbc1f58e4c8fe3212c43582ad10a9180e6f78e571cda387c6988a451c760bec30147e39b5a395c70f81491cc9085e3f18e40842b085410b82230fed1f8e65a8d35023e1f8a10ac825042a242a3f1ce4f1c4639dc17e8d348fb332a40128d2a8f2f32bc698811f0f2d1f4e5749055041e2cd42a347d18b6e41540a7852e8f9f3bdc10988428f933bdc10b883c8ee321f443c8859127621d43b847b5a02e41023cbce4b1c3e39b417e8d30869f38b4714834f1c55083e88980372222020410741b183621322372c63d04f114364e384ef007912e625c84db0f2d133e6758d2f0a1a133c014830b0f6a1b946518a23197114367238e491bda38dc70d8e5305f6143430147b586b6398c5628e1c8f67058c0a2460780fa181a17ec02905f913f622d84fc8bab1a4c2ea44c5898613123d4c7b50f65177e2ef87a88b27144c2c947c7844223aa287c22520690416157810484e7143c13947ab9b9a372c1aa8c908ef304f409b80068c07133414a860287ff43843d5886687bb1de41ee8e5906b632ba1f6c3ed06ca0ffa1f6cebd069e3b1202ec3ed00b91ede037801c8af714142b2436386c61eda2bcc57b0af11f161da910307b51d1e4b2846912a5149e31e827c8897113422583fd091d0fde3a3852687c30f841fb8f1c8f831f0465b904d195d1f063e08e4b06e639aa3e0c36d06ce39423dfc7bf1c590d8e3e0836306d23ad227dcc3b1c7e073c77c449b889a13ec24d47c3889a0ff424d47c19d8a3ab41b78ec08f7f38cc1b28e288f7b0b3c31047bb83e21b8a3dccea71d3e0d9474d47b79d9a3ac41b28ec0818f031c0b447b58232071c0e089ba8f67046455581c3137d1ec62f68ec68e772b241b989ea8abf19542e344ff89fe157c29486910e751ebe02586688b8b19542e2469d9d4a389c0e78c28805b00b426d869c8f5b1eb476782b1055622a23d6c839105220aa3d5c46b08de264211bc237053d1ea611c82a08ee3191440b451b8c22146c24444d789ae4482211c615084514ee29d87708f4f1e9c5e38359179d1e9e1b9835b18a91d267a387491e320bda344c0c50cd1166e2cd86888d331a648aa446188c611844ab47a5845229aa2bcc579019917ee348885a8b871a442e185fb02f51e8e2f68c5e81db195428280ec86370c6c34547a18bb205ea1f3c3fb07ce3b6a3cfce371c760d3c71c479d88a61194419478988c61e223cdc8b70512245a3cbcd011b52466c6d7479591660a1c44d4793915a0a1c44c478f91a610b446e478d88ca1184417478b91aa117441a478988de20d23c3cf77222d1e166208c3117ae2b2c60b4783817603142094555839215523bfc32100391df600881b68ef7390460381c91b4d193e327860a89af135c80c477987ba0d9c1a78cac8eeb) (ReplayFast.packedGroup 6 0x74e61580f11aa506663cd828b0e99065e31585a70a7505d63ba8d2682df13942eb4115802204541af41618b6a09ea0afd0d31ff505662b78eb6828f281409040dd8c4218ac06e413d8b1e12d42c44139885a1f9209bc35f20cd0486335856b21bd043e342838a821b110c20840e78ede0a82062d16b081a0a7a061c59f1f621ef205dc5230d01013602687f112ae0abc49340a5874a45fa026c7f105620aac49a404b8b56053c32685d502f500e61cb896c806b0f3417b40338a6a14cc41f40159e72382c79780a11d1d001e0b587b2800300540328001065a0cac0768203000e0b74171863702ce18a40bc863b02ea04641698f7f0722109401a8033009600e43c882a7099e1aac2168ae3169a04845bf403985ba2ae441d803784ae2aaa019c001000e18dc1958175084a05e431d839102ce18a47bf82e305ba03b401940358002001c31b832b02ea109400a81790c760e440b386291efe019419682d305be05bc16e80ed03ea07c401a80710f5e033428187bb0dfe0cbc39f81e715720e6c556403582f218ec1c882e305ba00ce0bf841d1571001e00a80010656080c01980a501461ebc0628421000e03b401a85390b4220f201ac0150002001c19685030b7a16e438f81f5021e0f5a019c007006603b429c8595101500ce00a804d006e00d400080070b7e09fc19590df0b7216f4281832d0a721c7c2d0859f021e00cc0b081f103d6093414f879f00720d3c0cc87930f5a0a2c2158289122100ce29c804d006a000419590df065a3dac01c4007802a001c052804d027200cc00a8007014a013480680010656058c86f80ed065a057c107877720020f2c2be84c3145202940cb813d02b2418a019c015000e0294026803700020cac0b190df01da0cb427980450a96057c29c80c7060a074a003c001002a0cac1968033000e1ebc0628783021a02ec7b580ed21e61cfa05dc001065a005401980070f5e02ec0628777065604343c180c300e2012c7b5850301da07d40f881eb0f7643cc13087f701ce079c099c3a11099001e00a804d026600041958015009a00d486f8007201a03b41968147026e28a408483cb0eee469c064413780020cac00a804d000e0cb451481370605051e0008015009a0cb40a34139827228a2107c0c9032e28a2101c06d1f69057e20a813d1451051e20a87791451031e141827f0f2500e60a3834e806705b405180068003005401980a521e600cc00a80a3014a012c10780390002031c1848a6f00e2452c076866900ca0ea42e48af31f6244540af85ff0e0603143a98791099e119482281f508221ef435885e10672074618886f306ed031e3a5803980720ca440980150066028c052804b018e057e12d91150691031e141803906520c240198a6f002a028c052804b01da083c0328045051e01c48a583a915e63ec42ff8703222a41140fa81f103d6090c33483d307721ef415080c5018e10443f1844f0d620d3459d833902be3e6c42682e882bf2cec16a85cd0dae1b6c34f86f503a20de440e835b09ee057c48482031bd5039e33480c3021608fa01cc033002a012c01c80a3014a1ba40388a6f01da17247f5911d0b3e07d40f881eb049a19a415080c51066039c0a3403984ae00cc537804b002a01c405180a501da00e40fa81f103d6096412187f71f62152c3de82a1018e123c27b884d21c2399c2a78e70807316845458689082500ce00a804d006619644fb8a28806700cc2e4804d00720ea2197c5a1082900ce0768015009a00e4197803521be00cc7da8073059a0f1c1d48af30d360e440f5904503ea090c1e9841d04c338ec7368e1f1bde1c6c735420f802a00dc02680a5014619a41de8261041d0ef600a8037009a0a3c10743a98b421a32107c1eb041d0e8e319876886af1a840394349817619a21a2c0292079031e73a88431c45030e06180c686070d5c1814133945204cc09c8006867f0dbc7174305833228a217bc74905ee0fe41f042a38cae10fa0f3c3bd12b9066e28b8519030905667da834900023fe40bf410f8a2e1c8a056d1470751009e3ec8029004e31d203dc5f907460e843f5406b8b22151c2e1401580d6079c528801480d7079c864807b0652437c537815922c22944182832d01da01ac00b807d0c0e066c056873f032a1ba42d08fb103d2043c3de844b091a0cfa035c1e7009629bc03d832922c229441828159065a03b4822801d00d61ba42d0829304a2090c7d8862105461ac419fc33f068a33cc22a8f3c868b0d3459d8345044213da19fc451067e3cbc1b08cee867f0db41a98ce8860b079c5288305002b056403d8329065a012c822801507021ba2182c1590609079e0ac807b065a03b47da804d006e079c82286e90b420a4c579869a83cf0c1482286e904a2090c0f34305867e103c1828cb6881f0db41a98cac867f32bc72c83611cd50c161aa8e6082b301ec194832d0d1a1ba4076807b03da10e43e8806b065220143818a510966012c0f9832d0d1a096412b824302b2103c1498fb1067e1fd418284cf0f221d4c10087c310ee123426b440fa19206740d691b90869056603d81f303da10e45288243053e095c12c828300d60ca407688050e0612cc025832d0d1a14841498fb114de0cfc3fa83052296080429787c30a0e1234207815922be13dc3b8443980f60ca4196868d0dd203b421c8293100d))) (q (ReplayFast.packedGroup 6 0x18e14f86b3081900c610c887e8037119446e40158062031c00a852b0c9a018c212401582ee140c895852f22fa08043808511020e006c00a90ff215e195c2d681ef000205fc0fa83dd0033411c0ba4015806205dc083801b2232140c8958701040245f42908271065a0c9c0bd801504ca0c7c1198415048d0056193838b065a140c20284090496036406b8015088a028407381a1082a21dc04c8019023621340e3427182ee07d4083801b0a0644ac380820122fa00c4138841304ca0ff4122427181ae1054122410785ba09cc083417780c61722018c031018f14a43b340318062018e29c801a8063018c295803080c7031c03181ed208a099408383bf019205fc1fe877680c7018c06381070b921db428181ed03ea092c0a2816f083a05fc82287f30f260dc20a2c5ad21a646ec293406380c6031e29485050d221712031c10700c643fc2d6831902fe0efc03186570b9243fc100876d0dfa16ac8229065239a00040bb833080c744b48958487154e123c031870107da07d40a2853f04e20992031c48f154e121c896912b020e050482282010b9219fc38083ed079a03048c4824b014a0f2c031825502fe3fec7168605018d01ae023806a887711ec3fd44298516244a212c6910b96140c24f404d809a10bc426402d838600b20a8c45f02a10266232809888430a3c42040858b6602120f2c5e303c90f36353849a87371a9c3e1402d8aa200b20a8c18b02a1005600a8eee821f043c1c6823b010d09c61e6827107350c7618e8120883f0bcc21d82f080c705ac0b9806287fb032c2bf83ca814337e475d8e9f1d7e028473d43e581e603e45ed43e18ca211d421443df897e16c486943cb898e0f162a38f728783199c0d786330d1d0efe0008174875b000419b439387c20ffa18fc319048f05fc0ba424582fe0f7204cc46f0131021618f841e80d7412c3e687fd05561f5a01ec3a50732261443282b11299006e035802700360214167802700d6006c04285c1007a0efa042c27302ce0c9c7b5817b157100f600d85bb004e14ac2fe824323720c5200dc1f3222a2bcc3fa912d004e0a3c18c852f0a2a44ac100806b04ae07d44dc8001048641147b883d3007a0f04857801b00f604cc3bd403da08a0f4c7d88af32372006c0428145048e00f2042c3931ed611cc0b286eb010a025c7208c071b4e07241224085810a2fc46078c030142302a1c9c6b1075a029200cc7ad048a20dc4158019105902163d680f11a6a0724680406b851e05fc18c852b05c601ac1c982cf01090efe28183e48727009c147817f06320b8c295806b0d22078c26f8243237210821c7c2250f310c66297912d225617d48e0853e819b005c06683bf0695006e70f8e691b5a39b4606857109b6072400d41b58cd60c641c940c58bbe03140da84c881170e3c4e3808a875b021c34286ea873f0e7c1d2839912ed0e7e40d839710110b1616283fd07bd0b162ad841e842b029455c4185873e19b446f417ba256080408780a48243021c1c840278002009a08dc1150375029e10a889111be08743f64027814e29bc01340a7866e16fc0f980271fd206140138651204207d412c81f3066e009c16286510b761a4c08d8475014e05fc7bf833102ce05ec1d683dc814f009c19b852b03da07cc34986f90ca2029c84e820a814f16ec08d84750a06095c775828f048616040de812100260f2a013c1f5004d026622e89a2804f029c16e802704e60cda04bc099012d0a4e62f81c31bbd029e19b80270526029c1394293866e16fc0138185866e09cc171801f02fe2b344dd824307de3adc2b88aa8804f0a4c01340858d26046a013c1f50156009a01ec6eb0149009e147824304b207b40fa833704ae0b3c29585e70b761a4c37c856d066219ac01e817f004e10942a58797088602940c2838507b900f6105803d010a0f12221c01f1f662b320ecc1d9224109163e587e10fda1fac82f87e682bb09140ae443f833a1ce221cd13701b50a061408600886b1e0457b8318832706a408c819284271d4c15584352362084c4734435844205f2045c38d0716022c765403d8a1a00f2111c4f70f5a0e7c11187cc814b1c74052403d8cbe12fc01e44259c8a34a447c8e36884319743238580829b12140a6414582da05940a2441d841a197c10586330c5a131c05f9184882b131c7b940338a6614d44298033056223ea1c9c9c7036e13a401d839280870a7c0b58042814b02944068397163504ce09984f6810f021c36343ad870a44fa15dc625057505a63ce878a82770eb43e54135827604d40b4440f85c212e2031c0630c290fb6896820106f10f96323860c87c311ac2348838877b254c43382b113210ab646e82ad11650eb63f682af0fb90ea66ff8e871e0a0284787427384e614ba1cdc3ad05310de6353844c86ef1cb41f288e519bd0d7e7138c29012a32f21adc6470c15026631f809901362f0204bcca71c76025c60341c7838e072c0e08be680871acc14f816d00850d3e6ff8b9f1c210d2619b84ff0af50c4689081f8860b2e9476a85ef1d990c0e14582891219065e2d4819685ef35a40778c3a85ab1d443ef42a79c8a390c2f58e3e838f369c0e38c0684b70bdc3c9421780c2085a0f2c1e522f508fe11f81c103962fa211fcc09038e36a20c9c0d50325083e61581c31b7d080e1f68eb50d7e3ab208ac0130229) (q (ReplayFast.packedGroup 6 0x98c02a81f5000a03dc0ad80370f5a01ac1458c0317e20a54497403783e207d40f5826304ae092c0218001006e3e0404e9179208e09ec13e852713da186c0b58163026e0cca0adc0c50272099c70c8e431c8a15c4268817907a6056c2c68f810eaa334c05883db1c7905e633791cd0841056e7228e4309a238642b883d30b1a1d5405883db1c7a334c202820681ef052c0c2400583e207ac12b824b0086031409c80db04ce098c02a81f50bce16b429390f507a603dc002817f13da05663128543084900161e985e7042a38647218e45208e134488b80051c6d03de0008223032d03167b880c501ed04e603781930dc9036e0bc82f1097a058c3b940438a72092c12b800104c601540f581f503e204e4021814b02fe1e0409f8223030a02f406d80f91881036e06d815918763bec0e5852316b505662f580f9187d036e067844f208e334c06d82ff1cfe3a041f1815881b7329406d82d516b620641128641093214cc03c8895114220ac16c826b04da174430f82970209036e0e5828902b502f6182904706823a72021c1f504c607c40f58257049604e406e8001008606647138c051c6a37a47198e170e360f4c06d80bd046e05ea021c001043a018c13882a10026010c2c5421d842a0d0466985c90eda038c28f86910629085610a83d3087108560008177043a138c0bd8e42840f0004039870f21ea081c1e981978f5a01ac0bb413984ae098c02a81f503e205040c980d91f56411409c8197060a1e4c23483bb1c7d065e0cc8e33067e38a20bcc2f3083e092c31190d2827f018c044821880ab015412b800101b241141a4405584ae07ac0fa82630e1e19540cb85c6806f00dc0bc8167015d00de1c980ed04c618c431482e105c60b740bf8acd00aa050409f8ac1155a18342f78199006d015607682e305ba05fc31d807300aa08521c9c6290c2d0c161828ea91d4617ac753435f84b2090c03b41358cb6418457d813486b70204057432387e20fa4699431788a6116c46e42bb89aa163213bc001210d08167628cc31d3e3b1c6a98a391d7d06ce11a83de82c320044114139829605fc125825d04ae098c06785f5083a05840ea81dd036604e43b686ad01aa035c102413982fe098c20e81dd0296095c12e813904ee03543b686ac84ef032411191651d520f647504139836605fc131841d03ba07ac0a580010496097412b80d901ae088c356873318520d7c6dd900f038604e43f44205833200046528223038e0b541c9879516b629d44158105114106ce0bf82570bea0c8a0a5c00102fe092c12e825704c602a413b81b3040a052c0f681eb219a3dec822811b01f22eb2102c25704c605fc12e824b04ee052c87a91cd0142027433891b50b9d06ce131817f04ba092c13b814b21ea0284102414b8496097406b86ad082a19e40f681e1036618441ad84c90802052a13bc547057646942cc4219a1321d920f1c69d039a072c61e40c3889a030a0d8c59f0c9a146a0a7c3fb062d04ee27289b8824b077c24181b080ef049474c845104ee39f471280770002309c0e580ed024a3a6474990b30aa601c40f581f121d60a7c8d88e8480ef049474c82771cfa07ac0f88e251bee3a1413282e7019e01dc6dc841d038207f444185311fa21a8423e841b014e08644138f1f0be241ea03bc1eb03e209dc80b8c271d0a39f471282e7039601dc04d8e92824b04940fa8cba824b000471282771cfa07cc74282e704ca07b40328aeb184e02540e580770712418457d829f026a20ac3d681250a56053c74a869103c501de3ef86a108fa01dc09d4451880e32ea225c43d15ed09de0008c2704ae03c46a44041808207ac3f590cb00da143400e904504ee455a0d5c5d1055e06aa0a6cfef052a1aa436582b28153112c1d682d108a20284038814d208e02a20a6c451014201c40a644518da211420a6c14d208911461688fc12089005e00b877e813b188c04e444b85a2112c226c6930c41112e000869901410e9e00a83a683df07840f74145828a35dc1ae8d70888b34fc1ac8d3c85ff309460b85ed184d069617f81a483471a440d144438ae202d43434435800202aa057c001015d108e21788c883b7142c0ed440d8b4244620dfc1bf143a281a129c0ab01410576129815c869710d43be834a8297188c2f94135832a052c06a813487db067404180ae87bb148c6f081fd1c250f36810848c877f17bc2718e78877739c42f68e7287170fd46c541358ce604d21b8c96f072a263a191c2630d2243fa08dc7a7023505f60be88a682b730e40ad8c30803b010400e431fa2ba21e20bbc17718250c76191831d1e4a1344791431d8996133479342719ee209c213cc27904fa13b47a843198706184a16dc4d50cc909ce3a984650f21066e0cd8fb884e3177c264424594de1232119c8db0a46237210ece3f1ce639c4710871b1be108664538881043a1f72100c505220a0b6a0bdc06b0f5905de5f88c07182a1c6c601414586de0d646c1411b9896310c1b08bc2802f005c1dd8422820f11843a340e780260c72063c3e31c9502860f980158142167c00a40a181ce411406380150a7244ac8968701040245f4050824d03ea051418c824481cf168400a40c781ce028482280c681cf005407380a10a521502073c5010b35031e000834880371e2400d88388143096400a4099813221dc43d845b10e5) (ReplayFast.packedGroup 6 0x46e409e8335183e0c043aa8757016e28e43828663177e0ecc27a81eb082e136c2868be4817303c400640ad9f92016c1f68072814f0c241d6409593d22a92035cc3b182e17ac2b881d880c33be47a685ed1e95013e1be8c5680930f9c6b74045843e0e3a01dc2db145d003612b8001001a01045f0803b1af6008c0088d9d1b1e096401684cd04a235b41218d370aca073c588809b009215546bf8d0d0cd6271c3f5828d010241b445a82190f3100ee0068257008201140008be1002236741288d6d0486351c12c802d1a6e15940e78b11009e00ec0f582951a41013e12b800d04a235b412c802d1b3218442f788de808b095c0068011008236740008be1190e34dc0e780950aca02ac58887ea807741141e984cd237236543c38b7c804f10d40504011802203b4022832d004d004e00083308023096412b802d001a090c6a3857104a235b4147844d00022f840278d7b064e35fc6c785030b8216ec52d80131a1a04ec7be91b50eb63fe400880ad1b0a0d541a88c871b3246e401d856721660de41e6404f809e3ada009c30f17c20cc482283d3029236548dc8d99215e17bc25288dd038634da006c06106e6095c121800d18ee018412c802d0172004c63983ef0e35004e12b8243001a31dc03083090026029c12c802d017217b457b806b06ee0fd421e8c8480d710cc01684d10b1a1d5438283b5190610f41b78c8480c3018412b800d18fa096401680b9048631dc02e8c73003a029a030c257026a01841b68d7280c3096412b802d01720174053836d1a36007628e904504a2090c12b80611ef62bdc40f821700d615240738ff90686007413a80cc826b090c2034013801a096412b802d048615c400940a7801a095c053835306c23202053c257001a31fc1b68d8080bb299c38d4013880e31da006c25904ae00b405c85ed0486004c09a800d237241140f583d300ba029c69f8d430a1215bc0ec400d8026096412b802d0172090c0f58445028a142c2b885ed09a200320a2cd1906b2345a006c00d0eaa161a006c6a3016215c4006413584b2004c12b802d0172090c0a2904507a607ac02e80a71a7e0d746a240a78bda15c438d81d90a12346202ec16b0aa6346c38d8d408027096412b802d0172069c82281eb036e004c10380a706ca0172053c38b1ae5004e0d38187087a02bc0db825103d6096412b802d017217b4268852100b610f42ee89ab09860f3c00983c91f92145c25e8507088200b42b89045037601c41158387014e34446958d011a5a0a5426e8196814f084c2438135014d084e32782cb02fd02be7e4805b00e61224041819d015d061e0f581b7034e411412c8257005a02e42f682130a161c6c14a8e6f030e36241b28d74830f00b4268818716fa154c0ffc1ff0d71084e8228d1706ca346a103c71b1a3e0dbc68b41b784ae090c0d390451a7a0d946a041a787a602e412c8257005a090c0f5816b036e1c6c0d385531a3506de12b824304b200b405c83d303d605ac2f68d130a1606dc0ec856f1a8635041b28d3d23720da46a241b78aa635020b5c16b1a49069e1e985ed09a215c438d858d03b21d5428387051f5e10cc1da8d1d087a347c1b48d1a8173096412b802d09a209441218d3b00022f5c0db8d63017235ac0d38d5f061a0f4c69481cf0aa2100c88b41d989a20fdc2c641a797ae34a40e78551075502e605c825104ae06dc6b1800117ae096401682431a76069c0f58d151a52016c186832707a635946b0855301360c1c68283691ad246e46b384190d2e099c7fd83d502dd06de12b825103530d4c6b241a79abe066e1b28d648173000405c8521070102e612882570172066c6af40b9834e094412b8c7b17ae090c69d83611ac602e41ba8d688173018428e9121061a3dec0ec85dd14560f4c1bd84331ace1f1405c8267076219ac6b041a784a2095c63d824303ba0d8440f8d628337094412b837318f5065e0d382f909761a5439a80b308ae0aea0c9cbe1184a31bc17e8c4a82f7123424483830b3a09dc3094179851e09fa0b5c71b1a21056e02d83d10462220a029c0b50ae2014a0a5c1f50f75042e0858236827306f425f83c5036d04de1728212826b14f41c881650961044e08985e522f503de1cb86fa81b7167430440c580e204d201cc371074200e205ec31f07420e54432409d82fe009c178406ba19a13bc7fc402d805a010404e8da080830004022402d808200b40358045a10e0282020c045050601040168d9100d62f8c0768da11a72026c2a987eb06be3de41288243015642cc0f58d23053e44ba022c02d00d62f8c07c8d5c808300b40358be3008235740e58d38808300b46c8806b17c629840208c8903d607d469c8da10386343c1a9813b1b0e1e040cd4041805a01ac03280bd04a63682016c02d00022f8a016cd39005a026c6c8402d9b3e03146448045066a03e46ae81f51b4215440e7804501da07ac0208d23005a343a062c0bd1b4201940228252817b0db46c8409d9afa0d946c8406b9b220cb46be836506ce36840fa8c88807706a408c8a29007600fc2b3405582e609f43ad4043852a300201bc2a7077e0eea002c05503d607d40f8826304ae092c02180db0272031400280370296088c05e80f6806f00140f881eb04ae092c02180c50272036c0008e27180a00dc0bd400583e207ac12b824b0086031409c80db0002)))) (q (q (ReplayFast.packedGroup 6 0xee71d8fdd06ca390a015c08300fa05b401583d70b5e146417a87bd006329bc247402b803e03b404080a302ca0bc40b9827902da1d8401580810106059417880ed14de133a015c02b078604dc1a7803b00860f8c03b82930061010e1d48dcd1d5a08fc0fe815a8077316475f8e8d039600c614a817c8057399413080c71cd9007e001801f081a411200fc04f02320b7c17082dd0056007c03281eb05a62a3c5548003052a2aac13483031125007e015801f00761cea015c02b003e0b7c171803100860c440df4043806212cc015816705c6010a018c04f02320b7c17182dd00ca07ac169800300a600c40fe913315a60a5444088e3043e1fba029c00303ea18c416f82dd000201c43d487bd0f59013e015811905c20b8c556804f00ca07ac1698a9515ae000c0fe8aed038209a443f404f8056007c4fc83671615010e076809c807712cc050403180062a440188a92805700ac0f884b3007600c40f9824913de101c573403b8006007c0f982be8063046417082e305ba0704134889500621f6a015c02b03e227aa015c01f06ce2ae2014c4e502bd0096043838c801b15943f54003801a03c4001401d83920c92001c09f00020104006825104b2000c6378c3f0ae200740128bff052a2a9435d80b10e161b9c3aa814f189641148dc83d318c2183c89d8c4f064e31aa012c251008200040018c3f001a090c12c82570056064c822802907a60094635402b823e07ac5e74029803a027c12c80410002000c637857104a230fc00691b903d631845e78a83206644ea012c01d04a201040008003187e003404f80b50486096412b81eb179e009408f80d3032619ec8dc83270e0a31843078c4e803b09440208001000630fc12c8c6f001a319c09185ef003a07ac5e7836b18b900761288041000230fc12c8c6f013e00340218bfe8007027c000800d04a2090c12c825700063104268801d208a0f4c0148c3b0bd600ac0f58bf3180e142c0358553186d00ae5e08bbb004a110a014c00104a2000c01481eb17820db461b402980060944000801d237230e482283d3013e09646208571001a2fcc0148c3d081644ec13387550e0a069430784db186619ac5f3402980060944000801d237230e482283d304b23104268809f064e30cc30787050eaa445a00ec25900020944001824304ae1e12001c09f00020104006801d000615c426885ed005200ac01d8bc3023e029c0a683f917ea3124225811a807717b4268904523720f4c0538bcd06d22f22015c00d0006027c2b885ed00520074000802b022e048c0f5803b208a46e41e9871b17f500ee0278c48805300a41fd803a809f07ac5fa871b00a60f4c621843d015d00ae00185ed013e000400682fd005607ac5fa8043852a0252015c0030bda134404f8571003a0004020800d04a2090c12c8257208a46e40f583d302ee18442c6875f012a1b3c15a82e500562f7c1008184805720e411080ed0915000e00e800d013e02d40008259008600ac0279045237207ac1e98c691802048c2f882b30d921b34351867d03b6000c069404f989a0d9462f404397a2010c8dc83731899010e5e8837518d100ae04f800104b2010a00ec2590002090c180809f001a095c00e802b208a0f4c208804f00ba134438d858d0eaa1d5c3ac87050cc61d1405380b703d62fc45fe85511db212dc27a40b7813e0074015904507a61c6c0008bcb177a0ed42198af717920d4c5e340a7804a047c221405d803a09640008243060231b402e8bd106da317a02ec4cb001a027c05a800104b207ac60a8c010aa20a5428581ff045d013e00e802b208a0f4c12c800104860c04006809f016a179c2f68c6d18c6132c027822f0d761adc33e870b0cc6183c1da911b18a210cc62f854f00ba045c08f848d17a20d4c0568c5680bb105c82283d3001a027c05a800104b2034c0128bd109ea07ac26d850d17dd013e2f6904507a6003404f80b50002096414a82af180207ac5e8802501a619ec38283b508662bdc62f835318ad00ae12c800104860c04006809f016a010412b831d17b200ac2f68c4d00520c2c1a286e1055e2ad2015c2590002095c5ec82430602003404f80b500563134631802906161b840588705045e0ed414a843318020d6457b8c5680570964000825717b2090c180809f0056003200ec2590002090c180809f001a095c00e8bd900ba17b4027405d801a027c05a800104b2313401484d306160d14370811f01622f44117804383d6010a027c4d100571c6c2c6875d0dce053c6238bf5147207ac5e1401d864e00742f6805c803b41141e982590002090c180800d013e02d46318c5f18a2183c0a484190e1a1c1c5f786bd0dda1394116822f04ce0a540de8c0100560074027831280bb41141e982590002090c180809f001a134402e858d0eaa1c140538a390c1e2f140f58bf6814f000462c8bf906a60074629409f8002010400682510486096403b80a7016e02e460b82ff019a411419383d31836039c8dc8c1f0602027a073cc1d06d23082066c07711f2306205bc00d0002010412180cc813f02dc66e8419013d029e121800d0002029c07380f11841039e121800d0082000406683690ba5029e12180010082003405380cd81e23092053c2430002003412880a701e2305a053c24304b201dc00683f30002029c2e984d10bda02e46118c190a9e) (q (ReplayFast.packedGroup 6 0x432013c02d1aae009c63c80a71aa229a41b48d5a805b02bc1bd802718f2028c0568d4d014e35441938d4f065a2f54017830d07a6113c2f484a1005a10642b783130de21c241d783b3086602cc7d78517024102be0138c79014602b46a680a71aa20c9c6a7830d07a6016c89383471ab610cc057844f0bd2128401684190ade13441d787050ec502be0138c79014e35448938d5b06d2355a053c02718f20d4c05340a3815a028c6a6402780ca009c1b68d5a815b0d9c63c8365014f07d46ad40a38082356c6a983691aae17a42e4409f9fa2029204ec34b0369026e79e85ed1e7d02462148794810f3eb404385030d15021e18d8334810b0214353408388c62352040c2b70472004203ec1af0841007600e809080d3007485e40238212002200ec023003a09640798558804701a4131801d89d6007401183ef0b45008e533801d803a02042ab80410a6e13ac01185a3010613c45a287050eaa4114204807d00d1020e00e80232372168a011c01d0102155c020853709d600042cb80230106138427840838b2e021c24a849306b207ac296805b087a26ac0398fc9015a145c076808320aa24144d085cd1f3a086c4af4087828203c4034407d99ba07c423b401d808214dc2b4801d06de168a00ec56900fa010429b84eb0102155c0438069013a15cc00e8329144e139a00ec5970ae617ac24a849709260cd421887130e2a1c4439087410eae11c400e858506ba045c2b0856d0a5a1c3c0f5809b138d027619680f10b2d021e2b4807d008214dc27585eb09a2411420284f102a62d12040c0410a6e02041ba8568810313ac020853701020dcc2d14081810246e42784081892e124c4da407d87d613aa03bc6570e3101ae0008019015501861458846809f03b414591bc80730f0c06481fb0071012e22790ae807300e40258127000207ac21f404b824e07b41678081000245540d840398096013c040800122aa01f403080ed00d621a44c9828b00ee079c877803880d70ffc0278101009501860c582e501da263c1de82210516123c1ff8e3f056e0182027c04b110e013c03e88c6809f128c040800122aa01ac417818b01da232432482e5074211948e287270e621cdc36e82eb0f26013c465852309fa06ac46286d91145013e167804f081e06c2035c82f05ca205415582811145018632491690db61b547cf87370222219c4c880bb1265012e223804b11d9013e0358126809729bc3a190ef0096251407689550a66255c0008953031a041c027824f0a9a050c456848f039e07340018c2c803f007c2b3404d803e0452025c01f009500de00f82c2806707045f54031803e0824177402b81da20ea00cc00321d607c40fa81eb00da01c400c802b0066027401882450a0629bc353848f0b4229bc000806501da000c3b69055006e3fec2d6863d166a149c37c824b0a3e0cf426783e4806f013431e827e8067425412285db0f7900ae00c800100e201b40f581f503e2019400190eb01da3e3c01b81990056177c84a809b0ea611bc019808705ce01845ad83dd110501860e581c117d900ce076875308de4254000866b1ff613a40dc84bd1f5e04a401982f705ce01840e581cd18c901865ad8883103203dc45840338006092c131858b054100ae000806501da000c01982630056027c09c91cd00c2056482a406183321d4c7fd803b08de018427d82871df5027e574804c80670664076809f002216842ca8793013611a4019409f849a0a64208904504b500de00185ad0c7a1084148868f0a4e06bc125824d006643fc139403385ee1eb427b81cb012a148c6334019800201b400180190b5a149c125817480330274000807103ea07c400190eb03320064019803704c616843c98469182203bc6994033800600c637480308033000c87581f103ea02740cc803303d600640b78ffb09ca1aba019c03704c61684822879308d20c8c72640198002000c00c809d03e20004198800321d60c9c5378032813b07d40f880c28137151c82a4095893a205a043c0ed030200040e38b5b073a148c3208131116101360768753033211bc0c080010076071c5ad90d702f900ee0cc82af06061eb2019c01f015607d40f58ae9018a452c03290cb216603b401d83d70f7e0664019847f0cd2042c0ba80d7009900ce7dc81e5109a13dc019824e80ff16843b6407d833a0d6a03bc46702e101d608585df079501ae0f68f8e80c7000c23e405d89a20fcc892401180060992006c0631abe00346b5832d002100366b280011a5201ac68281c5008213cc6b6855100ba00345eb406b808213cc6948d6d0aa201740358bd7039e003604d800c80d7405c02ec05d1abe018e020819b1ad9017602e8d6b000200465eb801101f2352a02ec0411ada01740d48d6280bb01046b6805d18f60db46b2405d80e2019407680411ada35941b48d6900ba3f24822800108e62f5c05e80f901ea04bc7df86610daa2cec1a681cf05d101760208d6d1aca0da404180411ada35942a7807100ca03b4694800117ae3e741f681cf116a20dc46d812f1f7e1b5407c86de80a70f5482a404f92ae148c4aa404383ba04fa015c25d003e000c1318673018202fc067807f014602040b9816502da01d4076806505e2035406b81eb00c6411413c8761005611dc01d875307861ee40c0846b038e04bc0be839d112a1a0c16b80fd214d) (ReplayFast.packedGroup 6 0x2400a82b10a7222d200ac007002a006c00388c901a2003408b8009002e22d400e88a7007a02fc07f88d70db205745ad8e26807b05fc8c68042803b002400388c9116a191408b90f5239a11b4068815508422d6a00dc009002e1fac0c4800711920aa416082cd056e22d441b88a70c8a034423680fd0ba202cc0958155017e0754341828316b605fc3c085ad118201e403440159fa22d52004c8df059e001c5aa88df0b3e001c464800900ee10ac468400991be02a441b80071192005445a80d1002e1fac141828f113a037c00d817f0012011400e88a68037237c2cf80a9106e001c46483e111ae1164141801b0bb600f4310401b802a22d400388c911be02a441b80d1002e1fac0c488a7236210dc813401580c6237a004c28102fd001e00a88df002e1fac02d88db032201ec00480c10e4e1cc47df86dd000e20dc35a88a70a7222d4025874f11ae15dc0bf4007a34e22d400b87eb00b601ec46d8191002a237c060872b0cea006c2ae888f059a036402388d700b2001c15c83b921be0c843db40478b42036405382cd08f615dc21d832f0822011c30c82988037019400d88d708f602f200dc065000f10cc00b87eb00b6236c0c8801511be01ec06087250dee0b3406c800700b21bbc86f88c1061e006a02cc5a1002e1fac02d88db0322005446f807b01821ca436088d10106038402c80b70dd1005602d88db00ce22d432580170fd6005415482d1057a017c41b406785920056362805b11b616742428017106e11e446b80ff00ce0b2400a80ba80cf20dc00b87eb116a192c24882a92362176c00a861280bf030c453405b8012016c86e883680b712b402d4045822e005c3f582810089016e7e880170096235c23980a111be3f4402588d700be016c29280170fd6019c1e98cb302fe15dc00b87eb00ce22d446f82b1199e19140c188a701fa1ad407580c70d061b0c535825d023a3212025c0170fd622d446f82b1022e03fc025910b0d061b0c38b829d118202342a4878120e20754841405f802e3f4445a82b10fd607c402f88a70aee05fc71f405f80ce0ac432281830d6a03ac34185830d860014064405b802e1fac0338fd1116a0ac432281830262235c2398cfb03e23bea00bca6f11b6108c000843500da168406291a10b56005a02cc283051e168444e80110b4a09ba025c08f02fe22d4322800903ad007e016801e806f1db410640238c5e189a00dc33b00f20dfa004c01b0152006c0048059089e4072004c44f0012067c00d8009089e008c02d4009806e118c004801b089e012c02d80ed11b608cc03d87e901b2168402f88b3044a063c287918f055a0a0c096809080bf236c29a888d00be15dc156405f91b614d444685a100be15dc452405f8fd222cc46d82250c8a0bb436986c301b201ec05e80a700ca08a433b815721f1012e86e801a806f006c86e801b089e016c06c878f076e168420840098036012c02c805b00121e3c1db808513cd0026025805b00b2006c22784630212002400080ed11b608cc08488b3006e062c043834d117e14cc82b81430f21012e22781ac806f0654037401b806e012c00d4037859e024c02f80cb089e05a423588c7074e1764035852b094e1a440fb800120c2435401b40cb80be20d4049c651089e12a202fc44f08ca1e743c685d901b602842ec842d10620edc0498449176a18cc2fb805e81931e9400840c788de2e2c15890a0818b0cc4012833480d71674035406180060182061c0fd092103063219182817f1d3c158909f095d021e0008086817b0b343fd40bb8c9a0c6428d40b98d0a1c0a05bc32d013102c66528039030a02c4059882b106e08943e540b388da0412058c7dd1142089445340af859e0372053c2cd0021027e04f8d31000603cc716409f84ae000460680f91c5902661f281d28107104c8a2801080c306bc092402d82da131c2bc802c807700ec03087ac80ff05e407480e50cd22bea039c76d1ee501be1548bb080d71934163405b862e020c46c40598206237423488c6807b195c81080a0804b4114001803d00da0cb486580ed004a43ac537805904aa10841e0806b0496009c02d80f11855016e267817480b3011c01e90eb14de452c03f80e30a0601b419690cb01da00941938065061207c40f58019029605bc10691590cd21dac0138011019610447f6844f0d621e4419c84cf0bc20742023c071007b4114282803d03e20284226403d807a07c42a2403d808e00f406c81eb065a01bc001876d00b205fc0534059841a015e03e816e808f0284023803d03e21c3c03980570a060e6c24680991e7e3bbc79e85ed00b6399a023d0dd00e6015c02c91370e1e02840f88503215e195c8238011008e1be4845824107463e42023c4c30006127a01ec025065a00f428280a5014242bc823873d000630ba01ec1f1004a14141968327013e029425690dd058a1c3c03980570a060e6c1cf8353015e02c41d2803d1182011c61a40b1901e148c40840af872e0e6441288030faa20840a882b108323b9202dc5030a721b8c0c2402580b602bc19382cd0e1e44dc012405b815e0c9c7fc832d00060014008810f00b60d5c2828246815f0c9c38186250c66000c2e340ad8bd63bba053cc0d1a6203bc71640a380320012016c23b0021009e6a980ad1a9a029c6a880a3005a009c057832d061a0cf4281808701f6))) (q (q (ReplayFast.packedGroup 5 0x109c006801f0075009e105865f02e600b2007c25d000a003a010c0350071002e11e800a803b46d402680e30df2169c8044017803a005c30e4009801202c2002c0090009007600481608037002411140198012029200bc00910010056004817e802700240d0400b8fd2002600190eb000202ac0f58013001210d400580150c69002e038827714de002c0768363091a044c09981f10f71005682285a10049004e00080170026005403f80b901160e144e38fa513da01f2009ca6f0025005e537802b001500560d98b3502c60d6a009c00b01da02441d0804f16b5002613b80ae800f005c29080030026141400c801b002630a400381c70a8a002400a8011014602ac04b81f91006018414287f8802b002427280148027000c00d8c0701da004a00dcc07186e154c00b4009801200a200cc24b0006008a00bc041187d004e0f18006801f01040fc400d80920032005c001001610d400180191855002e007800100160cda007c00b001e10d40f88003071207ac00090b300da01c413b801904060d8c74f8441054a11343d6400f886a07c4001838903d6027c007800b00da09dc0e58ec5040602bc29180530129003e005843500e209dc07680070006027c0e581f103d61ee41b18389015e29bc0bd909509ed002e00980010016000c04c400b80023eec184800f086a01c47b6825d0016006c00b87ac802710d407880030026006401340138612003c07680071eda0974009800b0712025404f401783ba01d2005c00b04ba010400b401b800230dc12b80f91d3d004e00d800b04ba010400e8f6d002602b477a401d9de63db4009401ba08e002a009c4ab0135003e00780130015005e82386108027000c04f826304ba004c1968025015603b402080af0a72061400b81cb1d8a1ec474f401798ba1e8c61b40138002005a007c00b00260004001809f001e005e00b81cb039a316a00bcc2b039e3b0a007c0030002027c00b84e5001e093400ac5b90b2a00c402a83c4801f010401280030002027c00b84e503f6005412481e90c36003c0e58bdb18ba317c02e8c1c801f37d40138c2b1d8a3ae46fc8cc31cf6008417d802f016a003a00ac09f002207e40f08fcf040a072c00a40138016004c001809f0002005c4e380010669004e04f80010006005c0098ffb044e000c7fd9067007e000412a85ad049a0094055855f0d49005e10781cb0065004e000809f03e20b0405580ed0d49003e028800f1475002e00b801300160cac07c8c44801703b4789809f0082002c00381cf0002311200bc0031d59005662e8c3718be2f6c5e48a3918b100262d68ffa800f002441b8007119210bc1e388da8013) (ReplayFast.packedGroup 3 0x13940188061099243fc335814700121cfc33580d908760044262809d003202da004c0ed000e13940068061201646d40f08691006243fc0f680af03d2077429c801b0012004c011824b003900260768539003647340114007801a078437c800d03d207b40f581dd03be075429c80ed097e1654371876d042205cc0448639005a1dac00d80cf0002001c00481c3038e36ea006c00d04be092401b8503001e169c02a8072801f151c1e2816f0b5a0152006c041001e07e4013800d0a8e27b402b400d81da003c013804103f2037428187810a72130c2ca8081002200941fe823b046a0a6c20a856b028e189421280390042)) (q (ReplayFast.packedGroup 2 0x46094009801600240029047196e027c1b58e708017000c69b8001182603bc7194009801200143e0400981e234da003c0ed000e14e400a40078006001c584800d0012195c15181ef0345002600485a101da14e401c842f002e002c46d400d800e3faa004c5c9000f03b429c800d03c207ac0f48691000e) (ReplayFast.packedGroup 1 0x2c00380410f82000c0008175208a00142048041001200346598369013d0036004836d013d002e0038001000a000c0ba40098012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23982 : (runProg 6 (evenMask 217) (s23982,get4 s23982 0) p23982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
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
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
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
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4855,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,Z6064,Z1133,Z1133⟩,⟨Z2169,Z6792,Z2169,Z2169⟩,⟨Z3217,Z7450,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z334 79),(R Z5210 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,(R Z6268 u104 104),Z1393,Z1393⟩,⟨Z2387,(R Z6894 u104 104),Z2387,Z2387⟩,⟨Z3434,Z7582,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z634 15),Z5495,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6492,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2679 100),(R Z7054 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3690,Z7733,Z3690,Z3690⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5832,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2001,(R Z6631 u104 104),Z2001,Z2001⟩,⟨Z2961,(R Z7145 u104 104),Z2961,Z2961⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4895,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,Z6096,Z1200,Z1200⟩,⟨(R Z2237 u108 108),Z6814,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7497 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z378,(R Z5247 u84 84),Z378,Z378⟩,⟨Z1495,Z6336,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6944,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3514,Z7637,Z3514,Z3514⟩⟩,⟨⟨Z689,Z5643,Z689,Z689⟩,⟨(R u100 Z1800 100),Z6536,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2753,Z7080,Z2753,Z2753⟩,⟨Z3745,Z7765,Z3745,Z3745⟩⟩,⟨⟨(R Z810 u76 76),Z5863,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z2044 38),Z6671,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u124 (R u90 Z3007 90) 124),Z7172,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5095,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1287 u81 81),Z6132,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2329,Z6838,Z2329,Z2329⟩,⟨(R u63 Z3266 63),(R Z7519 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5289 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z6386 u88 88),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2532 113),Z6974,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R Z7669 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z715,Z5704,Z715,Z715⟩,⟨Z1913,Z6564,Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R Z7100 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3797,(R Z7830 u104 104),Z3797,Z3797⟩⟩,⟨⟨Z975,Z5990,Z975,Z975⟩,⟨Z2121,Z6720,Z2121,Z2121⟩,⟨(R u124 Z3115 124),Z7341,(R u124 Z3115 124),(R u124 Z3115 124)⟩,Z4684⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5167,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1333 90),Z6166,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u38 Z2359 38),Z6872,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3318,(R Z7544 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5431,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6416,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),Z7001,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3632,Z7695,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z742 79),Z5746,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1934 38),Z6599,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2906 u104 104),Z7119,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3854⟩,⟨⟨(R u86 Z1053 86),Z6031,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2143,Z6746,Z2143,Z2143⟩,⟨(R u127 Z3164 127),Z7393,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4776 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1168,Z6071,Z1168,Z1168⟩,⟨Z2180,(R Z6796 u88 88),Z2180,Z2180⟩,⟨Z3224,(R Z7468 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z343 79),(R Z5216 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1402 12),Z6288,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2396 u102 102),Z6900,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3455,Z7594,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z648 79),Z5503,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z6500,Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z7061 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3703,Z7744,Z3703,Z3703⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5839,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2019,(R Z6643 u104 104),Z2019,Z2019⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z7152 u104 104),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩,(R Z4196 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5061 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z6106,Z1235,Z1235⟩,⟨(R u44 Z2243 44),Z6818,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3252 127),(R Z7502 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z5257 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1500,(R Z6350 u88 88),Z1500,Z1500⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6949 u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3522,Z7642,Z3522,Z3522⟩⟩,⟨⟨Z693,Z5657,Z693,Z693⟩,⟨(R u100 Z1848 100),(R Z6542 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u86 Z2783 86),(R Z7084 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3760,Z7774,Z3760,Z3760⟩⟩,⟨⟨Z917,Z5883,Z917,Z917⟩,⟨(R Z2055 u36 36),Z6696,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7310 u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4528⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5127,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z6140,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2344,Z6844,Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R Z7523 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5295 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1541 86),(R Z6394 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6983,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3598,Z7674,Z3598,Z3598⟩⟩,⟨⟨Z720,Z5727,Z720,Z720⟩,⟨(R Z1920 u102 102),Z6571,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),Z7106,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3823,Z7842,Z3823,Z3823⟩⟩,⟨⟨Z980,Z5999,Z980,Z980⟩,⟨Z2130,(R Z6724 u104 104),Z2130,Z2130⟩,⟨(R u124 (R Z3121 u108 108) 124),Z7350,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩,Z4720⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5175,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1343,(R Z6238 u88 88),Z1343,Z1343⟩,⟨(R u38 Z2365 38),Z6880,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3335,(R (R Z7549 u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z555 79),Z5453,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1627,Z6444,Z1627,Z1627⟩,⟨(R u113 Z2633 113),Z7012,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,Z7706,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z746 79),Z5817,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1938 38),Z6607,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7124,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3873⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z6042,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u44 Z2147 44),Z6769,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3188,(R Z7399 u88 88),Z3188,Z3188⟩,(R Z4780 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1180 u88 88),Z6079,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2185 u108 108),(R Z6802 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3228,(R Z7473 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z356,(R Z5221 u84 84),Z356,Z356⟩,⟨(R u124 Z1427 124),Z6298,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2401,Z6922,Z2401,Z2401⟩,⟨Z3463,(R Z7615 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z659 79),Z5602,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1786 u36 36),Z6520,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),(R Z7068 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3726,(R Z7750 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z767 15),Z5849,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2028 u104 104),(R Z6651 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z2992 124),(R Z7157 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4244 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5067 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1262 90),(R Z6114 u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6829,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u127 Z3256 127),(R Z7509 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5263 u84 84),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1516,(R Z6363 u88 88),Z1516,Z1516⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6953 u88 88),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3546,Z7648,Z3546,Z3546⟩⟩,⟨⟨Z697,Z5683,Z697,Z697⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6548,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2806,(R (R Z7088 u88 88) u104 104),Z2806,Z2806⟩,⟨Z3764,(R Z7800 u104 104),Z3764,Z3764⟩⟩,⟨⟨Z961,Z5947,Z961,Z961⟩,⟨Z2105,Z6704,Z2105,Z2105⟩,⟨(R u127 Z3057 127),Z7322,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5137,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z6148,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2349,Z6855,Z2349,Z2349⟩,⟨(R u127 Z3293 127),(R Z7529 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u12 Z472 12),(R Z5300 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u86 Z1546 86),(R Z6400 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2546 49),Z6992,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3613,Z7685,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z726 15),Z5732,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1926 38),(R Z6576 u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2872,Z7110,Z2872,Z2872⟩,Z3831⟩,⟨⟨(R Z991 u18 18),Z6007,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2135,Z6730,Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z7360,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4760⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5180,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1366,Z6246,Z1366,Z1366⟩,⟨Z2371,Z6885,Z2371,Z2371⟩,⟨Z3392,(R Z7562 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5460,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1653 u88 88),Z6455,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2645,(R Z7019 u104 104),Z2645,Z2645⟩,⟨Z3647,(R Z7715 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z750 79),Z5822,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1942 38),Z6619,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2921 49),Z7129,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3878⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z6051,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u44 Z2151 44),(R Z6779 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3197,(R Z7407 u88 88),Z3197,Z3197⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4890,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,Z6091,Z1190,Z1190⟩,⟨(R u44 Z2191 44),Z6808,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3235 63),(R Z7490 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z369,(R Z5240 u84 84),Z369,Z369⟩,⟨Z1465,Z6311,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6930,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3498,Z7632,Z3498,Z3498⟩⟩,⟨⟨Z676,Z5627,Z676,Z676⟩,⟨(R u100 Z1796 100),Z6530,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),Z7074,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3735,Z7755,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z788 79),Z5856,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2034 38),Z6663,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u90 Z2998 90),Z7168,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5072 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1268 90),Z6126,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6833,Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R Z7514 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5285 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1532 90),(R (R Z6374 u88 88) u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2515 49),(R Z6958 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3557,(R Z7653 u104 104),Z3557,Z3557⟩⟩,⟨⟨Z708,Z5695,Z708,Z708⟩,⟨Z1871,Z6559,Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z7094 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3774,(R Z7819 u104 104),Z3774,Z3774⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5968,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2112,Z6712,Z2112,Z2112⟩,⟨(R u124 Z3099 124),Z7331,(R u124 Z3099 124),(R u124 Z3099 124)⟩,Z4652⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5145,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6160,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2355,(R Z6863 u104 104),Z2355,Z2355⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7539 u88 88) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z5306 u84 84),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6410,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6997,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3617,Z7689,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z734 15),Z5738,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1930 38),Z6591,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2881,Z7115,Z2881,Z2881⟩,Z3845⟩,⟨⟨(R Z1046 u22 22),Z6023,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2139 44),Z6738,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3153 127),Z7375,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4769 u84 84)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5187,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1388,Z6255,Z1388,Z1388⟩,⟨Z2380,Z6889,Z2380,Z2380⟩,⟨Z3399,(R Z7566 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z5485,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6471,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u36 36) u60 60),Z7026,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3682,Z7727,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z754 79),Z5827,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1949 38),Z6624,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2946 113),Z7134,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3992⟩,⟨⟨(R (R u86 Z1126 86) u88 88),Z6058,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2155,Z6787,Z2155,Z2155⟩,⟨Z3201,(R Z7427 u104 104),Z3201,Z3201⟩,Z4835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4856,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,Z6067,Z1141,Z1141⟩,⟨Z2170,(R Z6793 u88 88),Z2170,Z2170⟩,⟨Z3220,Z7451,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z335 79),(R Z5211 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,Z6272,Z1394,Z1394⟩,⟨Z2390,Z6895,Z2390,Z2390⟩,⟨Z3451,Z7586,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z645 79),Z5496,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 (R u100 Z2681 100) 124),Z7056,(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩,⟨Z3691,Z7739,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z760 15),Z5834,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R Z6632 u104 104),Z2002,Z2002⟩,⟨Z2965,Z7148,Z2965,Z2965⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4898,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z6098,Z1201,Z1201⟩,⟨(R Z2238 u108 108),Z6815,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7498 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z380,(R Z5251 u84 84),Z380,Z380⟩,⟨Z1496,Z6342,Z1496,Z1496⟩,⟨Z2454,(R Z6946 u88 88),Z2454,Z2454⟩,⟨Z3517,Z7639,Z3517,Z3517⟩⟩,⟨⟨Z690,Z5647,Z690,Z690⟩,⟨Z1808,Z6538,Z1808,Z1808⟩,⟨(R u38 Z2767 38),Z7081,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3756,Z7766,Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5865,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2045 38),Z6672,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u90 Z3010 90),Z7297,(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4492⟩⟩,⟨⟨⟨Z139,Z5099,Z139,Z139⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6135,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2339,Z6840,Z2339,Z2339⟩,⟨(R u63 Z3267 63),(R Z7520 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5292 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1538 90),(R Z6387 u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),(R Z6975 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3589,(R Z7670 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z717,Z5706,Z717,Z717⟩,⟨Z1917,Z6566,Z1917,Z1917⟩,⟨(R u127 Z2847 127),Z7101,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3799,(R Z7831 u104 104),Z3799,Z3799⟩⟩,⟨⟨Z976,Z5991,Z976,Z976⟩,⟨Z2122,Z6721,Z2122,Z2122⟩,⟨(R u124 (R Z3118 u108 108) 124),Z7342,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩,Z4692⟩⟩,⟨⟨⟨Z244,Z5168,Z244,Z244⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6167,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u38 Z2362 38),Z6873,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3320,(R Z7545 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),Z5443,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6422 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),Z7007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3633,Z7696,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z743 79),Z5747,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1935 38),Z6600,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2907 u88 88),Z7120,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3861⟩,⟨⟨(R u86 Z1057 86),Z6032,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2144,Z6747,Z2144,Z2144⟩,⟨(R u127 Z3165 127),Z7395,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4777 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1176 u88 88),Z6072,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2181,(R Z6798 u88 88),Z2181,Z2181⟩,⟨Z3225,(R Z7470 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z344 79),(R Z5217 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u12 Z1411 12),Z6290,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2397,(R Z6918 u88 88),Z2397,Z2397⟩,⟨Z3456,(R Z7598 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),Z5507,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R Z6506 u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2707 49),Z7065,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3704,Z7745,Z3704,Z3704⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5840,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z2024 u104 104),(R Z6644 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7154 u104 104),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5062 u84 84),Z88,Z88⟩,⟨(R Z1257 u26 26),Z6108,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6822 u104 104),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u127 Z3253 127),(R Z7504 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5260 u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1503,(R Z6354 u88 88),Z1503,Z1503⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6950 u88 88),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3524,Z7644,Z3524,Z3524⟩⟩,⟨⟨Z694,Z5659,Z694,Z694⟩,⟨(R u100 Z1854 100),(R Z6543 u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u86 Z2788 86),(R Z7085 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3761,Z7792,Z3761,Z3761⟩⟩,⟨⟨Z922,Z5891,Z922,Z922⟩,⟨Z2083,Z6699,Z2083,Z2083⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7312 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4532⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5131,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z6143 u104 104),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2345,Z6846,Z2345,Z2345⟩,⟨(R u63 Z3274 63),(R (R Z7524 u88 88) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5297 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1542,(R Z6396 u88 88),Z1542,Z1542⟩,⟨(R u49 Z2542 49),(R Z6985 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3602,Z7677,Z3602,Z3602⟩⟩,⟨⟨Z721,Z5728,Z721,Z721⟩,⟨(R Z1922 u102 102),Z6572,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,Z7107,Z2855,Z2855⟩,⟨Z3827,Z7849,Z3827,Z3827⟩⟩,⟨⟨Z987,Z6000,Z987,Z987⟩,⟨Z2131,Z6725,Z2131,Z2131⟩,⟨(R u124 (R Z3122 u108 108) 124),Z7354,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨Z275,Z5177,Z275,Z275⟩,⟨Z1344,(R Z6240 u88 88),Z1344,Z1344⟩,⟨(R u38 Z2366 38),Z6881,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3341,(R (R Z7550 u88 88) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z556 79),Z5456,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,Z6446,Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z7014,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,Z7708,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z747 79),Z5818,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1939 38),Z6608,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7125,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3874⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z6046 u88 88),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u44 Z2148 44),(R Z6772 u104 104),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3194,(R Z7400 u88 88),Z3194,Z3194⟩,(R Z4781 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,Z6080,Z1187,Z1187⟩,⟨(R Z2186 u108 108),(R Z6804 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3229,Z7484,Z3229,Z3229⟩⟩,⟨⟨Z359,(R Z5235 u84 84),Z359,Z359⟩,⟨(R u124 (R u90 Z1433 90) 124),Z6302,(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6924,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3464,(R Z7617 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z660 79),Z5604,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1787 u36 36),Z6524,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),Z7069,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3727,(R Z7751 u104 104),Z3727,Z3727⟩⟩,⟨⟨(R u15 Z768 15),Z5851,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,(R Z6652 u104 104),Z2029,Z2029⟩,⟨(R u124 Z2994 124),Z7159,(R u124 Z2994 124),(R u124 Z2994 124)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5068 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1264 90),Z6120,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z6830,Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7510 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z406,(R Z5264 u84 84),Z406,Z406⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6364 u88 88),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2509 49),(R Z6955 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3547,Z7649,Z3547,Z3547⟩⟩,⟨⟨Z702,Z5689,Z702,Z702⟩,⟨(R (R u100 Z1868 100) u108 108),Z6555,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2814 63),(R Z7091 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3765,(R Z7801 u104 104),Z3765,Z3765⟩⟩,⟨⟨Z962,Z5954,Z962,Z962⟩,⟨Z2107,Z6707,Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R Z7325 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1326 90),Z6155,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u38 Z2350 38),Z6857,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3294 127),(R Z7530 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z5302 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1553,Z6402,Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z6993,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3614,Z7686,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),Z5734,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1927 38),Z6579,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2875,(R Z7111 u104 104),Z2875,Z2875⟩,Z3832⟩,⟨⟨(R Z996 u18 18),Z6015,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2136,(R Z6734 u88 88),Z2136,Z2136⟩,⟨(R u63 Z3140 63),Z7361,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4762⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z5183,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1369,Z6248,Z1369,Z1369⟩,⟨Z2375,Z6886,Z2375,Z2375⟩,⟨Z3393,(R Z7563 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z5461,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1654 u88 88),Z6460,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2647,(R Z7020 u104 104),Z2647,Z2647⟩,⟨Z3672,(R Z7716 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z751 79),Z5823,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1943 38),Z6620,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2932 49),(R Z7130 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩,⟨⟨(R u86 (R u82 Z1120 82) 86),Z6052,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u44 Z2152 44),Z6782,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3198,(R Z7408 u88 88),Z3198,Z3198⟩,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4891,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1191,Z6092,Z1191,Z1191⟩,⟨(R u44 Z2193 44),Z6809,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3239 63),(R Z7491 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z372,(R Z5243 u84 84),Z372,Z372⟩,⟨Z1470,Z6312,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6931,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3500,Z7633,Z3500,Z3500⟩⟩,⟨⟨Z679,Z5628,Z679,Z679⟩,⟨(R u100 Z1797 100),Z6532,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),(R Z7075 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3738,Z7757,Z3738,Z3738⟩⟩,⟨⟨(R u79 Z792 79),Z5857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2038,Z6664,Z2038,Z2038⟩,⟨(R u90 Z3001 90),Z7169,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5090,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1271 90),Z6128,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2319,Z6835,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5286 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1534 86),(R (R Z6375 u88 88) u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2524 49),Z6970,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3560,(R Z7660 u104 104),Z3560,Z3560⟩⟩,⟨⟨Z710,Z5699,Z710,Z710⟩,⟨(R u38 Z1873 38),Z6560,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2837 127),Z7096,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3793,(R Z7821 u104 104),Z3793,Z3793⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5974 u88 88),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2113,Z6713,Z2113,Z2113⟩,⟨(R u124 Z3106 124),Z7332,(R u124 Z3106 124),(R u124 Z3106 124)⟩,Z4660⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5147,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1330 90),Z6162,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u38 Z2356 38),(R Z6866 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3298 127),(R Z7540 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z5307 u84 84),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6411,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6998,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,Z7691,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z737 15),Z5739,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1931 38),Z6592,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2883,Z7116,Z2883,Z2883⟩,Z3847⟩,⟨⟨(R Z1048 u22 22),Z6027,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2140 44),(R Z6741 u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3154 127),(R Z7380 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4771 u84 84)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5189,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,Z6256,Z1389,Z1389⟩,⟨Z2381,Z6890,Z2381,Z2381⟩,⟨Z3412,(R Z7571 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u12 Z586 12),Z5487,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6484,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u36 36) u60 60),Z7032,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3684,Z7728,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z755 79),Z5828,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z6627,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z7135,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4008⟩,⟨⟨Z1129,Z6060,Z1129,Z1129⟩,⟨Z2156,Z6789,Z2156,Z2156⟩,⟨Z3208,(R Z7437 u104 104),Z3208,Z3208⟩,Z4838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1153,Z6068,Z1153,Z1153⟩,⟨Z2171,(R Z6794 u88 88),Z2171,Z2171⟩,⟨Z3221,(R Z7461 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z340 79),(R Z5214 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1399,Z6283,Z1399,Z1399⟩,⟨Z2393,Z6897,Z2393,Z2393⟩,⟨Z3452,Z7587,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z646 79),Z5499,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6495,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u100 Z2690 100) 124),Z7057,(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,⟨Z3697,(R Z7741 u104 104),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z761 15),Z5836,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2015,(R Z6639 u104 104),Z2015,Z2015⟩,⟨(R Z2986 u60 60),Z7150,(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4902,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1202,Z6099,Z1202,Z1202⟩,⟨(R Z2240 u108 108),Z6816,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),(R Z7500 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z390,(R Z5254 u84 84),Z390,Z390⟩,⟨Z1497,Z6344,Z1497,Z1497⟩,⟨(R u44 Z2465 44),(R Z6947 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3519,Z7640,Z3519,Z3519⟩⟩,⟨⟨Z691,Z5655,Z691,Z691⟩,⟨Z1817,Z6539,Z1817,Z1817⟩,⟨(R u38 Z2770 38),(R Z7082 u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3758,Z7767,Z3758,Z3758⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5867,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2046 38),Z6692,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3037 63),Z7304,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4500⟩⟩,⟨⟨⟨Z141,Z5101,Z141,Z141⟩,⟨(R u90 Z1317 90),Z6136,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2342,(R Z6841 u104 104),Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7521 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5293 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1539 90),(R Z6388 u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2535 113),Z6979,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3595,(R Z7671 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z718,Z5725,Z718,Z718⟩,⟨(R Z1918 u102 102),Z6567,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z7103,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3813,(R Z7832 u104 104),Z3813,Z3813⟩⟩,⟨⟨Z977,Z5992,Z977,Z977⟩,⟨Z2125,Z6722,Z2125,Z2125⟩,⟨(R u124 Z3119 124),Z7343,(R u124 Z3119 124),(R u124 Z3119 124)⟩,Z4696⟩⟩,⟨⟨⟨Z247,Z5169,Z247,Z247⟩,⟨(R u90 Z1337 90),Z6168,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u38 Z2363 38),Z6878,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3324,(R (R Z7546 u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),Z5447,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,(R Z6424 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2624 113),(R Z7009 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3637,Z7697,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z744 79),Z5749,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1936 38),(R Z6603 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7121 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3866⟩,⟨⟨(R u86 Z1058 86),Z6038,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2145,Z6766,Z2145,Z2145⟩,⟨(R u127 Z3166 127),Z7396,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4778 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1177 u88 88),(R Z6075 u104 104),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,(R (R Z6799 u88 88) u104 104),Z2182,Z2182⟩,⟨Z3226,(R Z7471 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z346 79),(R Z5218 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1421 90),Z6292,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2398 u102 102),Z6919,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3458,(R Z7612 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z657 79),Z5587,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z6507 u104 104),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2719 49),Z7066,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,Z7746,Z3706,Z3706⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5843,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2025 u104 104),(R Z6647 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2990 u26 26),(R Z7155 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5065 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1259 u26 26),Z6110,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6825,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u127 Z3254 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5261 u84 84),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1504,(R Z6358 u88 88),Z1504,Z1504⟩,⟨(R Z2503 u108 108),(R Z6951 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3525,(R Z7645 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z695,Z5660,Z695,Z695⟩,⟨(R u100 Z1860 100),(R Z6544 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u86 Z2794 86),(R Z7086 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3762,(R Z7797 u104 104),Z3762,Z3762⟩⟩,⟨⟨Z940,Z5907,Z940,Z940⟩,⟨Z2084,Z6700,Z2084,Z2084⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7313 u88 88) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4536⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z5134,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z6144 u104 104),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2347,Z6847,Z2347,Z2347⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7527 u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z455,(R Z5298 u84 84),Z455,Z455⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6398 u88 88),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2543 49),Z6986,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3603,Z7683,Z3603,Z3603⟩⟩,⟨⟨Z722,Z5729,Z722,Z722⟩,⟨Z1923,(R Z6574 u104 104),Z1923,Z1923⟩,⟨Z2859,Z7108,Z2859,Z2859⟩,⟨Z3829,Z7850,Z3829,Z3829⟩⟩,⟨⟨Z988,(R Z6003 u104 104),Z988,Z988⟩,⟨Z2133,Z6727,Z2133,Z2133⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z7355 u104 104),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩,Z4756⟩⟩,⟨⟨⟨(R u86 Z276 86),Z5178,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1345,Z6242,Z1345,Z1345⟩,⟨Z2367,Z6882,Z2367,Z2367⟩,⟨Z3357,(R (R Z7551 u88 88) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z557 79),Z5457,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1630,Z6450,Z1630,Z1630⟩,⟨(R u113 Z2635 113),(R Z7016 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,Z7710,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z748 79),Z5819,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1940 38),Z6615,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2912,Z7126,Z2912,Z2912⟩,Z3875⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),(R Z6048 u88 88),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 Z2149 44),Z6775,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3195,(R Z7401 u88 88),Z3195,Z3195⟩,(R Z4783 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1188,Z6087,Z1188,Z1188⟩,⟨(R Z2188 u108 108),(R Z6805 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3232 63),Z7486,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z365,(R Z5236 u84 84),Z365,Z365⟩,⟨Z1452,Z6306,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6925 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,Z7629,Z3465,Z3465⟩⟩,⟨⟨Z669,Z5605,Z669,Z669⟩,⟨(R Z1788 u36 36),Z6526,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),Z7071,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3729,(R Z7752 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z786 79),Z5853,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2032 38),Z6659,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u124 (R u90 Z2995 90) 124),Z7161,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5069 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1265 90),Z6122,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,Z6831,Z2300,Z2300⟩,⟨(R u127 Z3258 127),(R Z7511 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5265 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6368 u88 88),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2511 49),(R Z6956 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3553,Z7650,Z3553,Z3553⟩⟩,⟨⟨Z704,Z5692,Z704,Z704⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6556,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R Z7092 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3767,Z7806,Z3767,Z3767⟩⟩,⟨⟨Z963,Z5959,Z963,Z963⟩,⟨Z2108,Z6710,Z2108,Z2108⟩,⟨(R u127 Z3062 127),Z7329,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5141,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1327 90),Z6156,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2351,Z6861,Z2351,Z2351⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7531 u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z5303 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6404,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6994 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3615,Z7687,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z730 15),Z5735,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1928 38),Z6580,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2878,Z7112,Z2878,Z2878⟩,Z3842⟩,⟨⟨Z1023,Z6019,Z1023,Z1023⟩,⟨(R u44 Z2137 44),Z6736,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3151 127),(R Z7363 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4765⟩⟩,⟨⟨⟨Z300,Z5184,Z300,Z300⟩,⟨Z1375,Z6250,Z1375,Z1375⟩,⟨Z2377,(R Z6887 u88 88),Z2377,Z2377⟩,⟨Z3395,(R Z7564 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z5463,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1655,(R Z6467 u104 104),Z1655,Z1655⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z7021 u104 104),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3677,(R Z7717 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u79 Z752 79),Z5824,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1944 38),Z6622,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2940 113),Z7131,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3881⟩,⟨⟨(R u86 (R u82 Z1121 82) 86),Z6054,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2153,Z6783,Z2153,Z2153⟩,⟨Z3199,(R Z7416 u104 104),Z3199,Z3199⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4893,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1192,Z6094,Z1192,Z1192⟩,⟨Z2229,(R Z6811 u104 104),Z2229,Z2229⟩,⟨(R u63 Z3244 63),(R Z7493 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z374,(R Z5244 u84 84),Z374,Z374⟩,⟨Z1471,Z6316,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6936,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3501,Z7635,Z3501,Z3501⟩⟩,⟨⟨Z682,Z5639,Z682,Z682⟩,⟨(R u100 Z1798 100),Z6534,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),Z7076,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3739,Z7758,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z793 79),Z5859,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2039,Z6667,Z2039,Z2039⟩,⟨(R u124 Z3003 124),Z7170,(R u124 Z3003 124),(R u124 Z3003 124)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5091,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1277,Z6130,Z1277,Z1277⟩,⟨Z2326,Z6836,Z2326,Z2326⟩,⟨(R u127 Z3262 127),(R Z7516 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5287 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1535 86),(R (R Z6376 u88 88) u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2530 113),Z6971,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3561,Z7665,Z3561,Z3561⟩⟩,⟨⟨Z712,Z5701,Z712,Z712⟩,⟨Z1911,Z6562,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z7097,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3794,(R Z7828 u104 104),Z3794,Z3794⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5980,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2115,Z6716,Z2115,Z2115⟩,⟨(R u124 Z3108 124),Z7333,(R u124 Z3108 124),(R u124 Z3108 124)⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5165,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z6163,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u38 Z2357 38),(R Z6867 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3299 127),(R Z7542 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z512,(R Z5309 u84 84),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6412,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6999,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,Z7693,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z739 15),Z5740,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1932 38),Z6595,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2884,Z7117,Z2884,Z2884⟩,Z3848⟩,⟨⟨(R u86 Z1051 86),Z6028,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2141,Z6742,Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z7381 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5191,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,Z6260,Z1390,Z1390⟩,⟨Z2384,Z6891,Z2384,Z2384⟩,⟨Z3418,Z7577,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z621 15),Z5490,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6486,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u36 36) u60 60),Z7034,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3688,Z7730,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z757 79),Z5829,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,Z6628,Z1978,Z1978⟩,⟨(R u113 Z2955 113),Z7136,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4024⟩,⟨⟨Z1130,Z6062,Z1130,Z1130⟩,⟨Z2167,Z6790,Z2167,Z2167⟩,⟨Z3211,Z7445,Z3211,Z3211⟩,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1154,Z6070,Z1154,Z1154⟩,⟨Z2179,(R Z6795 u88 88),Z2179,Z2179⟩,⟨Z3222,Z7466,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z341 79),(R Z5215 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u12 Z1400 12),Z6286,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2395 u102 102),Z6899,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3454,(R Z7590 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z647 79),Z5502,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6496,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z7058,Z2700,Z2700⟩,⟨Z3699,Z7742,Z3699,Z3699⟩⟩,⟨⟨(R u15 Z762 15),Z5838,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,(R Z6640 u104 104),Z2016,Z2016⟩,⟨(R (R Z2987 u26 26) u60 60),Z7151,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5058 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u22 22),Z6100,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2241,Z6817,Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R Z7501 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z5255 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1499,Z6346,Z1499,Z1499⟩,⟨Z2478,(R Z6948 u88 88),Z2478,Z2478⟩,⟨Z3521,Z7641,Z3521,Z3521⟩⟩,⟨⟨Z692,Z5656,Z692,Z692⟩,⟨(R u100 Z1847 100),Z6540,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2775 u22 22),(R Z7083 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3759,Z7768,Z3759,Z3759⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5870,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,Z6695,Z2050,Z2050⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7309 u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4524⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5116,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u90 Z1318 90),Z6139,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2343,Z6842,Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R Z7522 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5294 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1540 86),(R Z6392 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2537 113),Z6980,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3596,(R Z7672 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z719,Z5726,Z719,Z719⟩,⟨(R Z1919 u102 102),Z6568,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z7105,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3814,Z7839,Z3814,Z3814⟩⟩,⟨⟨Z978,Z5996,Z978,Z978⟩,⟨Z2128,Z6723,Z2128,Z2128⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7346 u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩,Z4712⟩⟩,⟨⟨⟨(R u38 Z262 38),Z5174,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1341,Z6234,Z1341,Z1341⟩,⟨Z2364,Z6879,Z2364,Z2364⟩,⟨Z3325,(R (R Z7548 u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),Z5451,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1617,Z6442,Z1617,Z1617⟩,⟨(R u113 Z2632 113),Z7010,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,Z7703,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z745 79),Z5751,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1937 38),(R Z6604 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7122,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3868⟩,⟨⟨(R Z1075 u81 81),Z6040,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2146,Z6768,Z2146,Z2146⟩,⟨Z3177,Z7397,Z3177,Z3177⟩,(R Z4779 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1179 u88 88),(R Z6076 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2183 u108 108),(R Z6800 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3227,(R Z7472 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z353,(R Z5219 u84 84),Z353,Z353⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z6294 u88 88),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2400 u102 102),Z6920,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3460,(R Z7614 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),Z5601,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z6519,Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z7067,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3725,(R Z7748 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u15 Z766 15),Z5847,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2027 u104 104),(R Z6648 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z7156 u104 104),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5066 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1260 u26 26),Z6112,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6827,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u127 Z3255 127),(R Z7508 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5262 u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1510,(R Z6362 u88 88),Z1510,Z1510⟩,⟨(R Z2504 u104 104),(R (R Z6952 u88 88) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3536,Z7646,Z3536,Z3536⟩⟩,⟨⟨Z696,Z5662,Z696,Z696⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6547,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z7087 u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3763,(R Z7799 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z960,Z5915,Z960,Z960⟩,⟨Z2104,Z6703,Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R Z7319 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4540⟩⟩,⟨⟨⟨Z194,Z5135,Z194,Z194⟩,⟨(R u90 Z1324 90),Z6147,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2348,Z6854,Z2348,Z2348⟩,⟨(R u127 Z3292 127),(R Z7528 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z459,(R Z5299 u84 84),Z459,Z459⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6399 u88 88),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2544 49),Z6988,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3604,Z7684,Z3604,Z3604⟩⟩,⟨⟨Z723,Z5731,Z723,Z723⟩,⟨(R u38 Z1925 38),(R Z6575 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2871,Z7109,Z2871,Z2871⟩,⟨Z3830,Z7852,Z3830,Z3830⟩⟩,⟨⟨Z989,(R Z6004 u104 104),Z989,Z989⟩,⟨Z2134,Z6729,Z2134,Z2134⟩,⟨(R u63 Z3127 63),Z7359,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4757⟩⟩,⟨⟨⟨(R u86 Z281 86),Z5179,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1364,Z6244,Z1364,Z1364⟩,⟨(R u38 Z2368 38),Z6883,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3373,(R Z7556 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z579 12),Z5458,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1631,Z6454,Z1631,Z1631⟩,⟨(R u113 Z2636 113),(R Z7018 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3645,(R Z7714 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z749 79),Z5820,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1941 38),Z6616,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2920 49),Z7127,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3876⟩,⟨⟨(R u86 Z1112 86),Z6050,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2150 44),Z6778,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3196,(R (R Z7404 u88 88) u104 104),Z3196,Z3196⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4889,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1189,Z6088,Z1189,Z1189⟩,⟨Z2189,Z6807,Z2189,Z2189⟩,⟨(R u63 Z3233 63),(R Z7489 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z366,(R Z5239 u84 84),Z366,Z366⟩,⟨Z1464,Z6310,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6929,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,Z7630,Z3467,Z3467⟩⟩,⟨⟨Z671,Z5607,Z671,Z671⟩,⟨(R Z1789 u36 36),Z6528,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z7072,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3733,(R Z7753 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z787 79),Z5854,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z2033 38),Z6660,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2997,Z7162,Z2997,Z2997⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5070 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1267 90),Z6123,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2317,(R Z6832 u104 104),Z2317,Z2317⟩,⟨(R u127 Z3259 127),(R Z7512 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5267 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6372 u88 88),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2514 49),(R Z6957 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3555,Z7651,Z3555,Z3555⟩⟩,⟨⟨Z706,Z5694,Z706,Z706⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6558,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R Z7093 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3771,Z7813,Z3771,Z3771⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5960,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2110,Z6711,Z2110,Z2110⟩,⟨(R u127 Z3063 127),Z7330,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4636⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5144,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6159,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2352,Z6862,Z2352,Z2352⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7532 u88 88) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z5304 u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6406,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6995,Z2594,Z2594⟩,⟨Z3616,Z7688,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z732 15),Z5737,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1929 38),Z6587,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2880,Z7114,Z2880,Z2880⟩,Z3843⟩,⟨⟨(R Z1044 u22 22),Z6020,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2138 44),Z6737,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3152 127),(R Z7370 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4767⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5186,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,Z6251,Z1376,Z1376⟩,⟨Z2378,Z6888,Z2378,Z2378⟩,⟨Z3397,(R Z7565 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),Z5483,(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨(R Z1656 u88 88),Z6470,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2670 u36 36),Z7025,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3680,Z7722,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z753 79),Z5825,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1946 38),Z6623,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2943 113),Z7133,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3885⟩,⟨⟨(R u86 Z1122 86),Z6056,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2154,Z6784,Z2154,Z2154⟩,⟨Z3200,Z7422,Z3200,Z3200⟩,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4894,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,Z6095,Z1199,Z1199⟩,⟨(R Z2236 u108 108),Z6812,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z377,(R Z5246 u84 84),Z377,Z377⟩,⟨Z1494,(R Z6324 u104 104),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6939 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3510,(R Z7636 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z688,Z5640,Z688,Z688⟩,⟨(R u100 Z1799 100),Z6535,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,Z7078,Z2750,Z2750⟩,⟨Z3741,Z7764,Z3741,Z3741⟩⟩,⟨⟨(R u79 Z794 79),Z5861,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2040,Z6668,Z2040,Z2040⟩,⟨(R u124 (R u90 Z3004 90) 124),Z7171,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5094,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,Z6131,Z1280,Z1280⟩,⟨Z2327,Z6837,Z2327,Z2327⟩,⟨(R u127 Z3263 127),(R Z7518 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5288 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,(R Z6379 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6972,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R Z7667 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z714,Z5702,Z714,Z714⟩,⟨Z1912,Z6563,Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z7099,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3795,(R Z7829 u104 104),Z3795,Z3795⟩⟩,⟨⟨(R Z969 u81 81),Z5982,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2116,Z6718,Z2116,Z2116⟩,⟨(R u124 Z3112 124),(R Z7336 u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5166,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z6164,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2358,(R Z6868 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3300 127),(R Z7543 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z5311 u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6415,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z7000,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3620,Z7694,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z741 15),Z5743,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1933 38),Z6596,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2896,Z7118,Z2896,Z2896⟩,Z3849⟩,⟨⟨(R u86 Z1052 86),Z6030,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2142,Z6744,Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R Z7382 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5209 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,(R Z6267 u104 104),Z1392,Z1392⟩,⟨Z2386,Z6893,Z2386,Z2386⟩,⟨Z3420,Z7578,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z622 15),Z5491,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2678 124),Z7036,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3689,Z7732,Z3689,Z3689⟩⟩,⟨⟨Z758,Z5831,Z758,Z758⟩,⟨Z1999,(R Z6630 u104 104),Z1999,Z1999⟩,⟨(R u113 Z2958 113),Z7143,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4028⟩,⟨⟨Z1132,Z6063,Z1132,Z1132⟩,⟨Z2168,Z6791,Z2168,Z2168⟩,⟨Z3215,(R Z7446 u104 104),Z3215,Z3215⟩,Z4852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23982 ok23982)
