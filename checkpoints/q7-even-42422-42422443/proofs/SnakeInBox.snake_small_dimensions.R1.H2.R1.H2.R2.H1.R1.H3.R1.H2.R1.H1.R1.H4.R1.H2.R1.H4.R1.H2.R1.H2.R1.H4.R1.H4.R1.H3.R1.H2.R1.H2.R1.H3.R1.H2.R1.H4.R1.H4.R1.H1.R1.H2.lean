import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s40152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 8707709970787567370278) (lf 57349)) (node (lf 10805780625) (lf 9298140877041540218896) (lf 10805780625) (lf 10805780625)) (node (lf 15638077639) (lf 1099000913752653832) (lf 15638077639) (lf 15638077639)) (node (lf 136904835899561) (lf 120952655151192) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92919001391241) (lf 3195235) (lf 9002956961756329164850) (lf 92919001391241)) (node (lf 102816082649227) (lf 1116985074618007580) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967695) (lf 105013293285396) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028083) (lf 7674674271766769500168) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155233932) (lf 1135014318682636312) (lf 945859281747066940) (lf 936836693155233932)) (node (lf 93696104730989123407855654) (lf 9298122875837170237480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003847) (lf 1004411580500721714) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298289549712696230074) (lf 7674674273965792755724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 720660063086346376) (lf 6862873421732043227152) (lf 9003074071839315427408) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 9150548936441364922432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 1062957277017636932) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 7748461254658811691028) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 873778601320824964) (lf 3293509) (lf 9002956955159259398182) (lf 873778601320824964)) (node (lf 30239724199943) (lf 6862945483724127797272) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175256455500754599946) (lf 1004410478438940684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 1062977068226936936) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3252619) (lf 8117450199120411656248) (lf 13624270987)) (node (lf 131403384971431) (lf 1116994970222805020) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712335) (lf 860288695038050342) (lf 1712335) (lf 1712335)) (node (lf 16712130803) (lf 7674728314962298044424) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 7674755369545411149892) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 9297996778346138517550) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882073) (lf 909828286174543928) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719069) (lf 9002893890470824935436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944730714125) (lf 1008885487810871312) (lf 9003056064037875679324) (lf 15944730714125)) (node (lf 138551351550138) (lf 8265123247394833252438) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990885) (lf 1062958376529264710) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 7748515297854340235284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3457359) (lf 8707746001783609655338) (lf 1613957)) (node (lf 1035927981531652230) (lf 9297978751853001097240) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832722117) (lf 1044940126306500620) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 6124985639985762959368) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 3383707) (lf 945857082723811384) (lf 1187981)) (node (lf 1369129474180055056) (lf 1135026961187029020) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 133605092909203) (lf 1062954526560845862) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950943288) (lf 1044909887320686600) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691192343) (lf 878307492936286266) (lf 9003002007648207601732) (lf 3691192343)) (node (lf 66524279021593) (lf 9298276001523035996206) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 936853738470637628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 8560280119092047478796) (lf 1007735) (lf 1007735))) (node (node (lf 516123) (lf 8043564121643404345360) (lf 516123) (lf 516123)) (node (lf 9445602264933595545760) (lf 860280996443275272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906709733) (lf 1062960569982378058) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 8117513229723985657876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3227993) (lf 9002839868166017318962) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 8043744270026546003992) (lf 128104447402121) (lf 128104447402121)) (node (lf 990906280788394124) (lf 828743701672427540) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443662547) (lf 7231871349203642138632) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973581) (lf 927848735286345744) (lf 8560172059089269456956) (lf 1140973581)) (node (lf 7852204083) (lf 7084387486198430908456) (lf 7852204083) (lf 7852204083)) (node (lf 7852417045) (lf 105014769680426) (lf 7852417045) (lf 7852417045)) (node (lf 1153058410315186360) (lf 8559955859918876213260) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 48932092846101) (lf 1117005970372755534) (lf 1062960569982320714) (lf 48932092846101)) (node (lf 1116998273120665752) (lf 7600923351756606799930) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 16980353243) (lf 1004411581708681284) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 9002776801278559600660) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 7600923328666862616592) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 945830694914506760) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1062963874087403600) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 6789203551122010554406) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 90119) (lf 3506491) (lf 8560172046994641551398) (lf 90119)) (node (lf 15100813457) (lf 756688302966538264) (lf 15100813457) (lf 15100813457)) (node (lf 14027366537) (lf 860278797688422412) (lf 14027366537) (lf 14027366537)) (node (lf 1925227) (lf 127558314950744) (lf 1925227) (lf 1925227))) (node (node (lf 6198790635083801870468) (lf 3178857) (lf 9003056040948131495986) (lf 6198790635083801870468)) (node (lf 1941675) (lf 864786790262095900) (lf 1941675) (lf 1941675)) (node (lf 131405532684431) (lf 1004423673115541524) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105330) (lf 8560117987306438590472) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3422724115) (lf 107215269134364) (lf 1044938474623008828) (lf 3422724115)) (node (lf 101717107859607) (lf 9298275998224501112872) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 105015306551346) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 8707691942095406694412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 828750302635262088) (lf 8043465042451602014224) (lf 1098993765584666706) (lf 828750302635262088)) (node (lf 68723839311931) (lf 9150593972437638709312) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 1098986069003329604) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018081) (lf 8707691946493453205524) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 1098969576328855590) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 9150341748868272947224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772278987) (lf 909804096918732812) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 1099005867393450088) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7674737348549831868472) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 981890277923356700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843409) (lf 1004410480183771174) (lf 1843409) (lf 1843409)) (node (lf 16577880279) (lf 8707745983091911983112) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946361877) (lf 963877534318641198) (lf 8707800059272789360708) (lf 1946361877)) (node (lf 31339772715033) (lf 8265006131814288850990) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526963769369) (lf 105015709204536) (lf 66526963769369) (lf 66526963769369)) (node (lf 139104664527037) (lf 936825694213242892) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569877) (lf 6715371526736136437776) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 9298167937122211463254) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1099000917913403462) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 8707745989688981749780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3342673) (lf 8707800044979138199594) (lf 2617368583)) (node (lf 7046766631) (lf 8264979098121896673304) (lf 7046766631) (lf 7046766631)) (node (lf 14832722061) (lf 1062926485121916940) (lf 14832722061) (lf 14832722061)) (node (lf 7449976937) (lf 6936642379230459625480) (lf 7449976937) (lf 7449976937))) (node (node (lf 5301723147) (lf 3539327) (lf 1044936275599753272) (lf 5301723147)) (node (lf 92487031319406406267060242) (lf 6715398561528040243240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1089988771729391762) (lf 860285396771553322) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955257345633878072) (lf 9003001974662858768392) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 8707800060372300988486) (lf 10268893319)) (node (lf 101717107875993) (lf 7896071254737473241142) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321755) (lf 105015977639996) (lf 6510321755) (lf 6510321755)) (node (lf 974943) (lf 9003074034455920082956) (lf 974943) (lf 974943))) (node (node (lf 516111) (lf 6863008529720864587792) (lf 516111) (lf 516111)) (node (lf 565315) (lf 1004403881100640264) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1099000918181838922) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 990873288056700948) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3440987) (lf 8117414167024857743410) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 8265123213309972791320) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970472298741900) (lf 846758100181942292) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16846315731) (lf 6789167505832317108232) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957261) (lf 1116999919636250640) (lf 891816086218522684) (lf 5435957261)) (node (lf 4094107669) (lf 9150422822457658785832) (lf 4094107669) (lf 4094107669)) (node (lf 7852466245) (lf 1062954526829281322) (lf 7852466245) (lf 7852466245)) (node (lf 8389615707) (lf 6936723446222775697420) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210772) (lf 1117010368419266646) (lf 8117513262709334491216) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665770) (lf 9150449853951027707962) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 936856481008582724) (lf 794719) (lf 794719)) (node (lf 1827007) (lf 7305712375291212873748) (lf 1827007) (lf 1827007))) (node (node (lf 8191210140627507527822) (lf 9150449830861283524624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 122604674023432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1099000918584492112) (lf 16577781959) (lf 16577781959)) (node (lf 3178801) (lf 7231952430489609371686) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 8707755006783841157158) (lf 1138821)) (node (lf 352291) (lf 927825091356753944) (lf 352291) (lf 352291)) (node (lf 114362498449544) (lf 860288693293219852) (lf 114362498449544) (lf 114362498449544)) (node (lf 7181262891) (lf 134153237332056) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3342697) (lf 846777890921480248) (lf 2885787659)) (node (lf 1548429) (lf 1116988373152940060) (lf 1548429) (lf 1548429)) (node (lf 8781650092566125265038) (lf 1062954525352886292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 7305757404690416893960) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 123158389325852) (lf 8707854098070271393852) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8264961095818015064110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 1062954527366152242) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419772) (lf 8117414146134136815628) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107144219) (lf 756683904920027152) (lf 9003056058540317540434) (lf 6107144219)) (node (lf 4362575901) (lf 8265105228598277226574) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564843680) (lf 936857580520210502) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162371) (lf 7674692292762348781588) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9002812842170206535722) (lf 9463472261)) (node (lf 100616656707719) (lf 7084333434206809341976) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 945860934504169484) (lf 15772246155) (lf 15772246155)) (node (lf 1941733) (lf 5460866824533992112136) (lf 1941733) (lf 1941733))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 8560199078488010473528) (lf 9887580933094851559428)) (node (lf 3154452497) (lf 963883575726948380) (lf 3154452497) (lf 3154452497)) (node (lf 1728595) (lf 1004418176765280294) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 936823495189987336) (lf 16577650871) (lf 16577650871))) (node (node (lf 83572884127876) (lf 878304194132918326) (lf 8560235113882099269700) (lf 83572884127876)) (node (lf 4362543129) (lf 9298086850338686091310) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357961290) (lf 1062954527768805432) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345131196) (lf 9002947933666353479692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280084) (lf 7895963147455695224848) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 9298276029010826690656) (lf 1564847) (lf 1564847)) (node (lf 1089999768121016514) (lf 111057050468426) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244301) (lf 9002920916466635718676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 1062942977796276266) (lf 10134560903)) (node (lf 3825541129) (lf 7896071238244798824472) (lf 3825541129) (lf 3825541129)) (node (lf 15906611409) (lf 1099000914021089292) (lf 15906611409) (lf 15906611409)) (node (lf 893009) (lf 666607517547266056) (lf 893009) (lf 893009))) (node (node (lf 13892722831) (lf 878294295977984016) (lf 9003002001051137835064) (lf 13892722831)) (node (lf 133603213598867) (lf 8264925063722461151272) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973368901) (lf 860290894329774122) (lf 5973368901) (lf 5973368901)) (node (lf 141303956283625) (lf 6124985642184786214924) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 1062958370959065158) (lf 14429642899)) (node (lf 136902151184553) (lf 8265069186607118663734) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241869853) (lf 1004423675799896124) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 7453232284685629177876) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 8264961079325340647440) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 882810539452432392) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 114362027802704) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 8560280123490093989908) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 7674728338052042227762) (lf 9740061028098481635332)) (node (lf 10994736874783047434250) (lf 9298167903037351002136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644900102929465414) (lf 1004410478975811604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 6936777487219280986120) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 878304192119652376) (lf 8560199080687033729084) (lf 79724190736521)) (node (lf 1387141674337452052) (lf 8043645199630836695080) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 6241689621) (lf 860288695843356722) (lf 6241689621) (lf 6241689621)) (node (lf 16980599019) (lf 8707610877302113878028) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 1135026965952036954) (lf 990906273405534288) (lf 84122774184073)) (node (lf 138001394393267) (lf 9298167921729048674362) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 1004418178778546244) (lf 1843423) (lf 1843423)) (node (lf 1056893) (lf 8117369114535909539860) (lf 1056893) (lf 1056893))) (node (node (lf 4362346525) (lf 8265069165716397735952) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 1044909887320743944) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 990907373118521426) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 8560118003799113007142) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8560226090190170095654) (lf 1204359)) (node (lf 1876101) (lf 1116976278524887064) (lf 1876101) (lf 1876101)) (node (lf 127557309071496) (lf 846753702135431180) (lf 127557309071496) (lf 127557309071496)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3342701) (lf 9002857885863061717048) (lf 10403029131)) (node (lf 129754989936780) (lf 1116992771199516700) (lf 129754989936780) (lf 129754989936780)) (node (lf 53331750412305) (lf 1099000914557960212) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 8117414143935113560072) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 878304193193394216) (lf 9003074060844199149628) (lf 14161207443)) (node (lf 1515577) (lf 7896044228741662457902) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 1004406083345154104) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245789) (lf 7674728317161321299980) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 864770297587531792) (lf 1098999263142838360) (lf 12550627467)) (node (lf 12953559227) (lf 9150566958536455831630) (lf 12953559227) (lf 12953559227)) (node (lf 876647) (lf 990900776048754758) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 8560136008302017871892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 846770194340085802) (lf 10000375941)) (node (lf 819750800968704134) (lf 9297942723055982067736) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027415749) (lf 76972190007308) (lf 14027415749) (lf 14027415749)) (node (lf 909359) (lf 630578720528236552) (lf 909359) (lf 909359))) (node (node (lf 1206980094371930116) (lf 3441021) (lf 8117504242315940200504) (lf 1206980094371930116)) (node (lf 4362412049) (lf 981902372551442460) (lf 4362412049) (lf 4362412049)) (node (lf 50033618214931) (lf 1004423674323501094) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077753) (lf 9002947931467330224136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10000416900) (lf 981891933365026870) (lf 1044942872669519940) (lf 10000416900)) (node (lf 8120639513) (lf 8265123225404600696878) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139091) (lf 882810542942093372) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872510601273245884) (lf 9002956940865608237068) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270363) (lf 6715398548333900709904) (lf 270363) (lf 270363)) (node (lf 106115557171361) (lf 860264503768612872) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258181) (lf 1044946177043005514) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 8560226080294565445652) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 9003074050948594499626) (lf 13355835527)) (node (lf 11342766217) (lf 7896134288639582126104) (lf 11342766217) (lf 11342766217)) (node (lf 14832672909) (lf 1004396185324437524) (lf 14832672909) (lf 14832672909)) (node (lf 7852679251) (lf 9002677715489687502856) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 878304191582781456) (lf 7674728343549600366652) (lf 13892706439)) (node (lf 133053390676114) (lf 7896026211044618059816) (lf 133053390676114) (lf 133053390676114)) (node (lf 7852499027) (lf 909832139498405930) (lf 7852499027) (lf 7852499027)) (node (lf 1153058410315284712) (lf 7674512144379207122956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 1135014321366990912) (lf 8707800062571324244042) (lf 1253401)) (node (lf 1116998273120780456) (lf 9150548930943806783542) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057693) (lf 1098983325056270396) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 9002758786880050085908) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 7896044212248988041232) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 909832137216704520) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1004423677142073424) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 9003056024455457079316) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778631) (lf 3490145) (lf 936846584934170674) (lf 10268778631)) (node (lf 15772016811) (lf 837761893560287260) (lf 15772016811) (lf 15772016811)) (node (lf 131405666967755) (lf 936830092729516052) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121131109) (lf 6936804508817045258248) (lf 8121131109) (lf 8121131109))) (node (node (lf 114909770817677) (lf 981891931351760920) (lf 8117504244514963456060) (lf 114909770817677)) (node (lf 1387172460931465236) (lf 7896134297435675148328) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 12544308438262711205908) (lf 1004406082942500914) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16846315707) (lf 7674647252368028483596) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349909) (lf 684626310076760080) (lf 8707854109065387671632) (lf 101715631349909)) (node (lf 7010609527555859234970) (lf 8265069192104676802624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 1004423676336767044) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 6936804515414115024916) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830169) (lf 8265105194513416765456) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 1062924286098661384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 1062972121699680338) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 7305757421183091310630) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 7674728331454972461094) (lf 90117)) (node (lf 12953329817) (lf 9150593946049359642640) (lf 12953329817) (lf 12953329817)) (node (lf 14027382921) (lf 860268902083624972) (lf 14027382921) (lf 14027382921)) (node (lf 15638241449) (lf 122610311200856) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268844169) (lf 3228003) (lf 1062947375842787378) (lf 10268844169)) (node (lf 1053944579064422538) (lf 1134999473395925020) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717255) (lf 81370236518420) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 7748461248061741924360) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155233928) (lf 107213658325020) (lf 8560235109484052758588) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 8265123222106065813544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1004413779524010034) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 828739303156154380) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278484) (lf 7084234350616960499728) (lf 990907372917162066) (lf 828750302635278484)) (node (lf 1548349) (lf 8265123235300205346880) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 1062957271447494724) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050873) (lf 828743701202665492) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3342661) (lf 990883183661350950) (lf 1089541)) (node (lf 56628540203047) (lf 7084306412609045069848) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 891817738975625228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 1062977062656868447) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3375481) (lf 8560172056890246201400) (lf 11476885643)) (node (lf 131403384971407) (lf 1135009369000722460) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206735) (lf 1004403883113906214) (lf 15101206735) (lf 15101206735)) (node (lf 16712130791) (lf 7748515291257270468616) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 864786790262095907) (lf 8707773037675025088580) (lf 1220629)) (node (lf 35737953558569) (lf 7600923345159537033262) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967257) (lf 1004413779926663224) (lf 8120967257) (lf 8120967257)) (node (lf 141304224719037) (lf 7674737324360576057356) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143888187405) (lf 1116971880478375952) (lf 9003074078436385194076) (lf 18143888187405)) (node (lf 532543) (lf 9150566962934502342742) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1062958370959122502) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 882786896731209748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3490127) (lf 891806190613872682) (lf 1105927)) (node (lf 1384489) (lf 7084387477402337886232) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 1044912086343999500) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 6272559592575707807752) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155205) (lf 3408255) (lf 8117513249515194957880) (lf 1155205)) (node (lf 1466419) (lf 1117015860944044060) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 1062972118746890278) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 1062924286098604040) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838675991) (lf 927848738104918074) (lf 8707908145663846449220) (lf 5838675991)) (node (lf 106115288719529) (lf 7084387493895012302902) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029609626) (lf 936852082962071612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 8707854071681992327180) (lf 1007711) (lf 1007711))) (node (node (lf 778267) (lf 8264925050528321617936) (lf 778267) (lf 778267)) (node (lf 1153027620231151776) (lf 860285394489851912) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443580645) (lf 1062972121162809418) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 8560235087493820203028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3277145) (lf 7231970451485188653106) (lf 1122313)) (node (lf 12416524425) (lf 8265105198911463276568) (lf 12416524425) (lf 12416524425)) (node (lf 1062963874826322060) (lf 1004403881905946644) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16443662515) (lf 747672310840082440) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973577) (lf 963877532305375248) (lf 8707746011679214305340) (lf 1140973577)) (node (lf 4094058517) (lf 7600896320263237877800) (lf 4094058517) (lf 4094058517)) (node (lf 6241853509) (lf 1004423674591936554) (lf 6241853509) (lf 6241853509)) (node (lf 1153058410180968632) (lf 8707529812508821061644) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 48932092846089) (lf 1135020368882270286) (lf 1098989367538155594) (lf 48932092846089)) (node (lf 1531963) (lf 7896071256936496496698) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 909834889686761540) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 6789203541226405904404) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 7896071233846752313360) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 1004418174752014344) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 1062963868517261392) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 7231925408891845099558) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 8707745999584586399782) (lf 155659)) (node (lf 15101075617) (lf 783709901133414424) (lf 15101075617) (lf 15101075617)) (node (lf 15637979273) (lf 1004393985764278284) (lf 15637979273) (lf 15637979273)) (node (lf 8255283307) (lf 129755190755416) (lf 8255283307) (lf 8255283307))) (node (node (lf 1138699) (lf 3211625) (lf 9003074055346641010738) (lf 1138699)) (node (lf 12684976269) (lf 963865983540641820) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092566125297862) (lf 1044940126843371540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136355885498596) (lf 8707691939896383438856) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570207763) (lf 113262784528412) (lf 1062952873400926268) (lf 5570207763)) (node (lf 135802102669479) (lf 6863008546213539004462) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 990896933328093234) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 9002839847275296391180) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 8264825971336519286800) (lf 8560280157574954451026) (lf 1269787)) (node (lf 4094124061) (lf 9298167925027583557696) (lf 4094124061) (lf 4094124061)) (node (lf 1013431976714698912) (lf 1099000917779185732) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249018049) (lf 9002839851673342902292) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 8707908129171172032550) (lf 1409392645)) (node (lf 100617059377319) (lf 9297915701458217795608) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893197963) (lf 936853735249412108) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 1099008064269221996) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 3506553) (lf 891813887195267128) (lf 1155085)) (node (lf 1071961176664260750) (lf 1008911876090232860) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712273) (lf 909832139229970470) (lf 1712273) (lf 1712273)) (node (lf 16577880247) (lf 9002893888271801679880) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946361877) (lf 1008913530592428078) (lf 9002947964452679057476) (lf 1946361877)) (node (lf 66524279136297) (lf 9150449847353957941294) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987498008) (lf 122607895248952) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 139104664395965) (lf 8117504218126684389388) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569869) (lf 6862945479326081286160) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 9298276023513268551766) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 936859779543466058) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 9002893894868871446548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3162451) (lf 8707809052178392956970) (lf 2617434119)) (node (lf 31338833174537) (lf 9150422813661565763608) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832771269) (lf 1062972117002059788) (lf 14832771269) (lf 14832771269)) (node (lf 909421) (lf 7231790284410349322248) (lf 909421) (lf 909421))) (node (node (lf 5301985295) (lf 107215269134371) (lf 1062950674377670712) (lf 5301985295)) (node (lf 102816619585683) (lf 6862972514117985091624) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 1004400584847409194) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554793) (lf 8707908112678497615880) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282175639) (lf 1116999922454822970) (lf 9002947965552190685254) (lf 12282175639)) (node (lf 136901614297257) (lf 8265006136212335362102) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 122608163684412) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 6789149498030877360148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 7084369458605781860368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 860290892048072712) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 945870277333106768) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1044916484390453268) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 8560136024794692288562) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 9150566928849641881624) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1004406080929234964) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 8707628889501600137224) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435957257) (lf 1135014318145765392) (lf 8560181066288524214332) (lf 5435957257)) (node (lf 7852236857) (lf 9297996775047603634216) (lf 7852236857) (lf 7852236857)) (node (lf 5973254165) (lf 1062972119015325738) (lf 5973254165) (lf 5973254165)) (node (lf 8389615675) (lf 7674593209172499939340) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252196339615170568) (lf 1135024766928781398) (lf 8560235120479169036368) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 9298023806540972556346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1004417079266902084) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 7674647256766074994708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1318945) (lf 9298023783451228373008) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 990866691188293640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 115461539430482) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 7453313359374526644262) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 8707773021182350671910) (lf 1204357)) (node (lf 417827) (lf 963853888912588824) (lf 417827) (lf 417827)) (node (lf 1044949476048404616) (lf 828739303625916428) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040960235) (lf 134155384815704) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3178861) (lf 8117414170323392626744) (lf 5033271307)) (node (lf 1941693) (lf 1135002771930857500) (lf 1941693) (lf 1941693)) (node (lf 8781650092016033906830) (lf 1062930883168428052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147507) (lf 7674692286165279014920) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 136352529055772) (lf 9003002003250161090620) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9150404811357684154414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 1062972119552196658) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 8560136003903971360780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 783705503086903312) (lf 9003074072938827055186) (lf 6107389979)) (node (lf 8389140541) (lf 9150548944137946316878) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 7748479269057321205780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 828755795830571050) (lf 10000343173)) (node (lf 127005875314855) (lf 7895990173451506008088) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 945832893937762316) (lf 129207314800843) (lf 129207314800843)) (node (lf 2072813) (lf 6789032397843495747592) (lf 2072813) (lf 2072813))) (node (node (lf 1206973497100812292) (lf 3375485) (lf 9002920936257845018680) (lf 1206973497100812292)) (node (lf 385065) (lf 981897974504865820) (lf 385065) (lf 385065)) (node (lf 6107619411) (lf 105014501244966) (lf 6107619411) (lf 6107619411)) (node (lf 9150697582724241866934) (lf 8117504215927661133832) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83572884127876) (lf 878307492667850806) (lf 8707809066472044118084) (lf 83572884127876)) (node (lf 8120705081) (lf 8265105211006091182126) (lf 8120705081) (lf 8120705081)) (node (lf 104575551798932480008470554) (lf 1062972119954849848) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345000124) (lf 945832893468000268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280076) (lf 8264898028930557345808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 105013293342740) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 122609103208522) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 7748569341049868779540) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 1098971775352111146) (lf 11208302727)) (node (lf 7046897705) (lf 8265006119719660945432) (lf 7046897705) (lf 7046897705)) (node (lf 14832771213) (lf 860278798225293332) (lf 14832771213) (lf 14832771213)) (node (lf 860241) (lf 8117233999950018412552) (lf 860241) (lf 860241))) (node (node (lf 11745222795) (lf 783705504496336912) (lf 8707908139066776682552) (lf 11745222795)) (node (lf 102266796662930) (lf 9150368779262130241576) (lf 102266796662930) (lf 102266796662930)) (node (lf 7852466259) (lf 882810541734133802) (lf 7852466259) (lf 7852466259)) (node (lf 141303956283577) (lf 6789068428839538032652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 981891934036115520) (lf 1098987168514900038) (lf 12282159239)) (node (lf 136902151184537) (lf 9150512902146787754038) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718605853) (lf 1044940129527726140) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 747678907909849108) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 9150404794865009737744) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 882780300131205128) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 114355585351760) (lf 1876165) (lf 1876165)) (node (lf 3522847) (lf 8707854076080038838292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098951421958) (lf 3408225) (lf 8707746006181656166450) (lf 9740061028098951421958)) (node (lf 10994736881380117200906) (lf 9298275989428408090648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 891794096455729172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131123) (lf 7231925392399170682888) (lf 8121131123) (lf 8121131123))) (node (node (lf 114908697059469) (lf 878307490654584856) (lf 8707773033276978577468) (lf 114908697059469)) (node (lf 1387172460931514418) (lf 8265006128515753967656) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 7852498965) (lf 1004403883919212594) (lf 7852498965) (lf 7852498965)) (node (lf 16980599003) (lf 9002758782482003574796) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094462613) (lf 1117015865977405536) (lf 1044949469739286608) (lf 101715094462613)) (node (lf 138001394393259) (lf 9298276008120105762874) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 107758515585092) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 8560090972305744085012) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830173) (lf 9150512881256066826256) (lf 6509830173) (lf 6509830173)) (node (lf 13893165191) (lf 1044957718224109576) (lf 13893165191) (lf 13893165191)) (node (lf 8121032805) (lf 1004423677276291154) (lf 8121032805) (lf 8121032805)) (node (lf 3391797) (lf 8707691956389057855526) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 8707800042780114944038) (lf 1597575)) (node (lf 15302197380) (lf 1134990677302804504) (lf 15302197380) (lf 15302197380)) (node (lf 1663051) (lf 1004406080392364044) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1062972122370768988) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3285391) (lf 7674728341350577111096) (lf 11476770955)) (node (lf 1433647) (lf 864793387331960860) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 860280998456541222) (lf 5436465169) (lf 5436465169)) (node (lf 7986896951) (lf 8560136001704948105224) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 878307491728326696) (lf 7674737355146901635140) (lf 12013756563)) (node (lf 4362543159) (lf 8043618181331607306286) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 882810542673657912) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 7748515293456293724172) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111115) (lf 927820693310242832) (lf 1062977062656868440) (lf 14698111115)) (node (lf 139101174472891) (lf 9298140911126400680014) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 1004423676470984774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 8707709960891962720276) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3342667) (lf 8117414162626811232298) (lf 1155205)) (node (lf 1035927981531660455) (lf 7084369463003828371480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14832771275) (lf 122604942458892) (lf 14832771275) (lf 14832771275)) (node (lf 7449731119) (lf 8117197971152999383048) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 3506557) (lf 8560226100085774745656) (lf 9731940491)) (node (lf 532521) (lf 1008923970718318620) (lf 532521) (lf 532521)) (node (lf 102158438020456222074355730) (lf 1044940128051331110) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528305946681) (lf 945830694444744712) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10201768068) (lf 1008913531129298998) (lf 1062957271447437380) (lf 10201768068)) (node (lf 35737953443865) (lf 9298140893534214635566) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439131) (lf 882808887433527356) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 1044912086343942156) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 6862972500923845558288) (lf 270359) (lf 270359)) (node (lf 141300197728441) (lf 666607518017028104) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 1044946171204460618) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 8707800032884510294036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 6936804531906789441586) (lf 11208417415)) (node (lf 15637749927) (lf 8043708241229526974488) (lf 15637749927) (lf 15637749927)) (node (lf 15906414733) (lf 860285395295158292) (lf 15906414733) (lf 15906414733)) (node (lf 7718199347) (lf 6567788562548890320904) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 864770297587589136) (lf 7748515319844572790844) (lf 13892968591)) (node (lf 1089973376620322962) (lf 8264961092519480180776) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6241804309) (lf 936853737262678058) (lf 6241804309) (lf 6241804309)) (node (lf 9445854497302812360888) (lf 7748299120674179547148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48929945346057) (lf 963883583041880142) (lf 9002947967751213940810) (lf 48929945346057)) (node (lf 1116998273120780440) (lf 8265123229802647207990) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8389369885) (lf 1099000917242314812) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 6936741465019331723284) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 8264979093723850162192) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 909801897895477256) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 1044949475577888848) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 9003074038853966594068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 8560226096787239862322) (lf 11342520455)) (node (lf 12550758539) (lf 864783491727163420) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 1004417076045676564) (lf 114912858300559) (lf 114912858300559)) (node (lf 991349) (lf 7231952413996934955016) (lf 991349) (lf 991349))) (node (node (lf 720655664502898824) (lf 1008913529116033048) (lf 8560226102284798001212) (lf 720655664502898824)) (node (lf 1387172460931514388) (lf 8265069178910537269288) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 12544308438262711091220) (lf 882810542271004722) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16846250203) (lf 8707664920497642422284) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094446217) (lf 6198790635077291409424) (lf 9003002014245277368400) (lf 101715094446217)) (node (lf 9224227824150620029098) (lf 9150512907644345892928) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 1044942878508122180) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034753) (lf 7231952420594004721684) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 9150548910053085855760) (lf 4362346513) (lf 4362346513)) (node (lf 14027382981) (lf 1062972116733624328) (lf 14027382981) (lf 14027382981)) (node (lf 136904835915945) (lf 1098993770618060882) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408183) (lf 846767995316830246) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 7748515307749944885286) (lf 155653)) (node (lf 15100813465) (lf 9298167898639304491024) (lf 15100813465) (lf 15100813465)) (node (lf 15637995657) (lf 666609717040283660) (lf 15637995657) (lf 15637995657)) (node (lf 16712016041) (lf 127556167467096) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342585993) (lf 3309923) (lf 1098976173398622258) (lf 11342585993)) (node (lf 1548459) (lf 819750793317302300) (lf 1548459) (lf 1548459)) (node (lf 113813078204559) (lf 122605479329812) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863588) (lf 828737104132898824) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 936836693155217544) (lf 107214597963804) (lf 9002956967253887303740) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 9150593959243499175976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 936846585403932722) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727732084845) (lf 8117396131735627300876) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828746454143238280) (lf 7600743184681767469072) (lf 1044950569250914386) (lf 828746454143238280)) (node (lf 4362575931) (lf 9150566950839874437184) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471083827036192) (lf 1062972120760156228) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050849) (lf 8117396136133673811988) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1044926379995103270) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 7895963151853741735960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328519691862294538) (lf 891789698409218060) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 1062977070374420584) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3408249) (lf 8707746009480191049784) (lf 13624369291)) (node (lf 131403384938639) (lf 927847081589604380) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 860290894061338662) (lf 14027448465) (lf 14027448465)) (node (lf 16712130775) (lf 882780299661443080) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946329107) (lf 864786790463569966) (lf 936856480538820676) (lf 1946329107)) (node (lf 35737953558553) (lf 7896071250339426730030) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 936849883938816056) (lf 6510288921) (lf 6510288921)) (node (lf 141304224522429) (lf 8707773006888699510796) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537050976269) (lf 1134986279256293392) (lf 9003074085033454960744) (lf 33537050976269)) (node (lf 516155) (lf 9298140915524447191126) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1062972120894373958) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 8117450179329202356244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 8707773023381373927466) (lf 2617319431)) (node (lf 3825541159) (lf 7896044216647034552344) (lf 3825541159) (lf 3825541159)) (node (lf 13624713357) (lf 1044957718492545036) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 6567707497755597504520) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3441023) (lf 9002956965054864048184) (lf 3154255887)) (node (lf 3959873587) (lf 1135030259721961500) (lf 3959873587) (lf 3959873587)) (node (lf 1089990970954113218) (lf 1098983323579875366) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643491687329514818043960) (lf 1098953083654438920) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838921751) (lf 963877535123947578) (lf 9003056050843736145988) (lf 5838921751)) (node (lf 106115288719513) (lf 9150422830154240180278) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956382669815962) (lf 1004417078730031164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007679) (lf 9003001976861882023948) (lf 1007679) (lf 1007679))) (node (node (lf 188431) (lf 9150368766067990708240) (lf 188431) (lf 188431)) (node (lf 1153027620231119008) (lf 1004400582565707784) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 1098989372571549770) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 8707809040083765051412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 7674692309255023198258) (lf 13745036271623)) (node (lf 15637881001) (lf 9150548914451132366872) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472298791052) (lf 846758098034458644) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957193) (lf 981891930814890000) (lf 9002893916859104002108) (lf 1140957193)) (node (lf 7852236851) (lf 7896044225443127574568) (lf 7852236851) (lf 7852236851)) (node (lf 7852499033) (lf 1044940128319766570) (lf 7852499033) (lf 7852499033)) (node (lf 2056315) (lf 9002677717688710758412) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 981902379597906006) (lf 8707854105766852788298) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 8043645209526441345082) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295962) (lf 909834883244310596) (lf 138553499295962) (lf 138553499295962)) (node (lf 1958111) (lf 6936777493816350752788) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 8043645186436697161744) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 105012487979016) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 1062972121565462608) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 9002812839971183280166) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 9002893904764476096550) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 819738698689249304) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15638077577) (lf 860285394758287372) (lf 15638077577) (lf 15638077577)) (node (lf 7315742795) (lf 129749620613208) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 3228009) (lf 7231970454783723536440) (lf 1006739467)) (node (lf 15906349227) (lf 981880382318559260) (lf 15906349227) (lf 15906349227)) (node (lf 8191291231262545068174) (lf 1044916484390510612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554908754148) (lf 9002839845076273135624) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570453523) (lf 117660831105052) (lf 1098981670956761148) (lf 5570453523)) (node (lf 135801968418983) (lf 7084369475098456277038) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 1044940128856637490) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68726792364093) (lf 7674692288364302270476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1946378251) (lf 9150269686876188377104) (lf 9003002015344788996178) (lf 1946378251)) (node (lf 8389107771) (lf 9298276011418640646208) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 909835989198389318) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248821441) (lf 7231970434992514236436) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 9003056034351061729318) (lf 4630618117)) (node (lf 96218610196615) (lf 6715398552731947221016) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772377291) (lf 936825694683004940) (lf 15772377291) (lf 15772377291)) (node (lf 1941739) (lf 1099008059235991647) (lf 1941739) (lf 1941739))) (node (node (lf 15944059559947) (lf 3539321) (lf 9002902921859335503928) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 1116998268757737500) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 936853736994242598) (lf 15101206673) (lf 15101206673)) (node (lf 16577781975) (lf 891787498916200456) (lf 16577781975) (lf 16577781975))) (node (node (lf 204821) (lf 1116999921649516590) (lf 945863679793578052) (lf 204821)) (node (lf 66524279136281) (lf 9298023799943902789678) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 1004423675531460664) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 8560226075896518934540) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85835946946058649289785356) (lf 7084306408210998558736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 9150593986731289870426) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1004418179181199434) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 891794095985967124) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 990885382684606506) (lf 4765048839)) (node (lf 57728185999399) (lf 9297996766251510611992) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513093) (lf 1098983321835044876) (lf 15906513093) (lf 15906513093)) (node (lf 7315726417) (lf 7674512142180183867400) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731956875) (lf 878285499884830736) (lf 1098979471933505592) (lf 9731956875)) (node (lf 133603213631667) (lf 7084333443002902364200) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 860288695306485802) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 9003056017858387312648) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429659287) (lf 1135014320964337722) (lf 990900775847395398) (lf 14429659287)) (node (lf 136901614297241) (lf 9150449851752004452406) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555816989) (lf 990896933999181884) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 6936723450620822208532) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 7896026197850478526480) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 846751503112175624) (lf 614467) (lf 614467)) (node (lf 1941733) (lf 1004418179583852624) (lf 1941733) (lf 1941733)) (node (lf 3408159) (lf 1062930883168370708) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 8707709977384637136946) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 9298140881439586730008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535523139655) (lf 882810540257738772) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 9002776794681489833992) (lf 16309182643) (lf 16309182643))) (node (node (lf 5436088337) (lf 107212584484888) (lf 7674755365147364638780) (lf 5436088337)) (node (lf 7852204053) (lf 7600923341861002149928) (lf 7852204053) (lf 7852204053)) (node (lf 7852466197) (lf 1098971775352168490) (lf 7852466197) (lf 7852466197)) (node (lf 8255135803) (lf 747674509863337996) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210760) (lf 1008926176385433690) (lf 8707809073069113884752) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 8265069188806141919290) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 945863686705791044) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 7748434233061047418900) (lf 2105473) (lf 2105473))) (node (node (lf 2214830105) (lf 7896134284241535614992) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 1004423672310235144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 115455096979538) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 7674674288259443916838) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 9002920926362240368678) (lf 1597573)) (node (lf 1384581) (lf 981868287690506264) (lf 1384581) (lf 1384581)) (node (lf 127556637982856) (lf 1004403881369075724) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846266603) (lf 1044956066809110620) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3244397) (lf 8560136028093227171896) (lf 5033517067)) (node (lf 1941645) (lf 837769590141796380) (lf 1941645) (lf 1941645)) (node (lf 1712209) (lf 1062972117538930708) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 7748479262460251439112) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 138551552344092) (lf 8707908141265799938108) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9297978763947629002798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1099000916571226162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 8707709956493916209164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 819734300642738192) (lf 1044956066809086040) (lf 12550627475)) (node (lf 68723839311901) (lf 9298122896727891165262) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 108858027212870) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 846758099712180244) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3244363) (lf 8560118005998136262698) (lf 1122437)) (node (lf 100617059360903) (lf 8264925054926368129048) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314768011) (lf 1004418175020449804) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 6936606350433440595976) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930122) (lf 3391869) (lf 7748569360841078079544) (lf 1206980094371930122)) (node (lf 532527) (lf 1008919572671741980) (lf 532527) (lf 532527)) (node (lf 7718264915) (lf 122606687289382) (lf 7718264915) (lf 7718264915)) (node (lf 2039929) (lf 8560226073697495678984) (lf 2039929) (lf 2039929))) (node (node (lf 10201768082) (lf 927848737836482614) (lf 9002956971651933814852) (lf 10201768082)) (node (lf 3825541145) (lf 9150548926545760272430) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 1098983324787834936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 8560235083095773691916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663780156267462668) (lf 9150341744470226436112) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575929) (lf 105015977697340) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 990902975072010314) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 936830092259754004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 8707854088174666743850) (lf 13355786375)) (node (lf 7046766601) (lf 9150449835259330035736) (lf 7046766601) (lf 7046766601)) (node (lf 15906513037) (lf 1004393986301149204) (lf 15906513037) (lf 15906513037)) (node (lf 13577380159482921549904) (lf 8559955857719852957704) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 9003056044246666379320) (lf 13892706443)) (node (lf 133053390700723) (lf 9297942731852075089960) (lf 133053390700723) (lf 133053390700723)) (node (lf 5973368853) (lf 1004410480452206634) (lf 5973368853) (lf 5973368853)) (node (lf 136905641238713) (lf 6936642381429482881036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 1008913531800387648) (lf 9003074066341757288518) (lf 14429642887)) (node (lf 136901614182553) (lf 8043744286519220420662) (lf 136901614182553) (lf 136901614182553)) (node (lf 8389402717) (lf 1062954528037240892) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 8560036929110215540756) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 9297978747454954586128) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 1004410478170505224) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 122609505861712) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 9003001981259928535060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098951421956) (lf 3440993) (lf 9002893911361545863218) (lf 9740061028098951421956)) (node (lf 12550791339) (lf 783718697226534940) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929432590) (lf 909808494965243924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599349) (lf 8707664918298619166728) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520417976457) (lf 927848735823216664) (lf 7748569363040101335100) (lf 88520417976457)) (node (lf 11363716799950966112276) (lf 9150449844055423057960) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7852302357) (lf 860290894866645042) (lf 7852302357) (lf 7852302357)) (node (lf 16980598971) (lf 8707628891700623392780) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094462601) (lf 1135030264486920288) (lf 1062963868517204048) (lf 101715094462601)) (node (lf 138001394393243) (lf 7896134310629814681664) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827031) (lf 122608700555332) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 8707664924895688933396) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214797329) (lf 9298086833846011674640) (lf 2214797329) (lf 2214797329)) (node (lf 15503909063) (lf 1062924286098399240) (lf 15503909063) (lf 15503909063)) (node (lf 8121032745) (lf 1044950569250971730) (lf 8121032745) (lf 8121032745)) (node (lf 3424565) (lf 9002839861568947552294) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 9002947947960004640806) (lf 1204363)) (node (lf 1368103) (lf 6420223625954293252120) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 882810539720867852) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 1098999268176199772) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3457393) (lf 7748515317645549535288) (lf 13624254603)) (node (lf 3154468903) (lf 963872580610506780) (lf 3154468903) (lf 3154468903)) (node (lf 6510223377) (lf 860285396503117862) (lf 6510223377) (lf 6510223377)) (node (lf 7986798647) (lf 8707709954294892953608) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 963877533915988008) (lf 891820484265033796) (lf 14161240211)) (node (lf 3825655849) (lf 8264979110216524578862) (lf 3825655849) (lf 3825655849)) (node (lf 66526963769431) (lf 882806688410271800) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067049149) (lf 882782498684698636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 963849490866077712) (lf 1099005860212703320) (lf 14698373275)) (node (lf 16980091067) (lf 9150593980134220103758) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 1044943978019749958) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 9002857866071852417044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 3359055) (lf 8707709972986590625834) (lf 1220741)) (node (lf 1035923583082487942) (lf 8264961083723387158552) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906513099) (lf 990868890211549196) (lf 15906513099) (lf 15906513099)) (node (lf 16040943823) (lf 8707493781512778776584) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155211) (lf 3539325) (lf 8707800052675719594040) (lf 1155211)) (node (lf 335889) (lf 1117010363385823260) (lf 335889) (lf 335889)) (node (lf 133605361377491) (lf 1044926379995160614) (lf 133605361377491) (lf 133605361377491)) (node (lf 66527500640313) (lf 8707809033486695284744) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 1098986069003272260) (lf 1237015)) (node (lf 66524816023593) (lf 9150593962542034059310) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1004410481660166204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 1062926485121859596) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 7084333429808762830864) (lf 778273) (lf 778273)) (node (lf 869299194305118368) (lf 1004384089891045384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 1044957722653294666) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 9002947938064399990804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 7674674294856513683506) (lf 13355901063)) (node (lf 101716168335497) (lf 8265069170114444247064) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611341) (lf 1004400583371014164) (lf 15906611341) (lf 15906611341)) (node (lf 16577896691) (lf 6789149491433807593480) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 864770297789153296) (lf 882808886963765308) (lf 7600842263877932630150)) (node (lf 4094107699) (lf 9150404808059149271080) (lf 4094107699) (lf 4094107699)) (node (lf 7852417093) (lf 936842187357421610) (lf 7852417093) (lf 7852417093)) (node (lf 1153058410315284664) (lf 666609716570521612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 981897981551394894) (lf 990902974870650954) (lf 31337759285257)) (node (lf 1116994424628641944) (lf 9150593966940080570422) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101305051) (lf 891820491177246788) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 765693306419363860) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 9150422809263519252496) (lf 1826971) (lf 1826971)) (node (lf 1876165) (lf 936853734980976648) (lf 1876165) (lf 1876165)) (node (lf 16040927463) (lf 1044949469739343952) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 8560054953404329705510) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268778629) (lf 3539297) (lf 8707800049377184710706) (lf 10268778629)) (node (lf 15772115115) (lf 963862685005709340) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967751) (lf 945837291984273428) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566565) (lf 7305739390291907379208) (lf 8389566565) (lf 8389566565))) (node (node (lf 7674566190327676371080) (lf 1116976278525206552) (lf 8707800054874742849596) (lf 7674566190327676371080)) (node (lf 1499191) (lf 9298086847040151207976) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1004410480989077554) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 9002812825677532119052) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349897) (lf 6420151563962208682000) (lf 8707908152260916215888) (lf 101715631349897)) (node (lf 9224227824150620029082) (lf 8043744292016778559552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537232) (lf 1044942872669577284) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056865) (lf 7453313349478921994260) (lf 1056865) (lf 1056865))) (node (node (lf 6509830161) (lf 9298122862643030704144) (lf 6509830161) (lf 6509830161)) (node (lf 15637995717) (lf 1098983321566609416) (lf 15637995717) (lf 15637995717)) (node (lf 15638257833) (lf 1099000918718709842) (lf 15638257833) (lf 15638257833)) (node (lf 3424567) (lf 8117414160427787976742) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 882796792335859750) (lf 548869)) (node (lf 12953329809) (lf 9298275985030361579536) (lf 12953329809) (lf 12953329809)) (node (lf 15638077637) (lf 1004384090159480844) (lf 15638077637) (lf 15638077637)) (node (lf 1117020816129425576) (lf 127550328922200) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11342651529) (lf 3342691) (lf 9003001997752602951730) (lf 11342651529)) (node (lf 1400973) (lf 837765192095219740) (lf 1400973) (lf 1400973)) (node (lf 131405532717199) (lf 990873288258060308) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982863588) (lf 8117396129536604045320) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 107214866432028) (lf 990895278289256508) (lf 1204243)) (node (lf 101717107957927) (lf 9298167911833444024360) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1004418177570586674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 8560117989505461846028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 828750302635278472) (lf 7895891089861657165840) (lf 1062964968028831826) (lf 828750302635278472)) (node (lf 35738222026781) (lf 9298140903429819285568) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890896033) (lf 1098986074036666436) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050817) (lf 8560117993903508357140) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1062940778773020710) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8264898033328603856920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 1004411577950584844) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 1099005860212703327) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624500363) (lf 3424633) (lf 9002893914660080746552) (lf 13624500363)) (node (lf 855780147877691534) (lf 963875879145439260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206735) (lf 1004406082137194534) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 8560172030501967134728) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946329107) (lf 878307492130979886) (lf 8560226106682844512324) (lf 1946329107)) (node (lf 66524816023607) (lf 8043645202929371578414) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 1004418177973239864) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527069) (lf 7748569336651822268428) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237020685) (lf 6420223621556246741008) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 9150593984532266614870) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1098987168514957382) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 8560172037099036901396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 8560226092389193351210) (lf 4764803079)) (node (lf 2751782921) (lf 8043618169236979400728) (lf 2751782921) (lf 2751782921)) (node (lf 15906611403) (lf 1062954524816015372) (lf 15906611403) (lf 15906611403)) (node (lf 1076488969238724782) (lf 6789068426640514777096) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5301739535) (lf 3506559) (lf 990893079266000952) (lf 5301739535)) (node (lf 3691405331) (lf 1135043453861691420) (lf 3691405331) (lf 3691405331)) (node (lf 981902380672499858) (lf 1099000915765919782) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445145505848) (lf 8707854069482969071624) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893331) (lf 981891933633462330) (lf 9003074065242245660740) (lf 10268893331)) (node (lf 136902151184567) (lf 7600923349557583544374) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 1004418178241675324) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 8707908114877520871436) (lf 974959) (lf 974959))) (node (node (lf 778263) (lf 9297942718657935556624) (lf 778263) (lf 778263)) (node (lf 1597507) (lf 860288693024784392) (lf 1597507) (lf 1597507)) (node (lf 1908965) (lf 1098989367538212938) (lf 1908965) (lf 1908965)) (node (lf 3490077) (lf 9002956945263654748180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 846774592386596914) (lf 13745036271621)) (node (lf 15637749897) (lf 9298122867041077215256) (lf 15637749897) (lf 15637749897)) (node (lf 1062970471896088716) (lf 860290892853379092) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880243) (lf 9002758780282980319240) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 1008913528579162128) (lf 7674737350748855124028) (lf 44531361882121)) (node (lf 7852154901) (lf 8264979106917989695528) (lf 7852154901) (lf 7852154901)) (node (lf 6241853461) (lf 1044957720505810986) (lf 6241853461) (lf 6241853461)) (node (lf 8389615731) (lf 6789149493632830849036) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054144109948558278664) (lf 1008923977362178134) (lf 8707908148962381332554) (lf 84628054144109948558278664)) (node (lf 94902964506261946789871642) (lf 8265006138411358617658) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 1004413780731969604) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 7231925398996240449556) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 8265006115321614434320) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 74773166751752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 1098992666073096272) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 6936804525309719674918) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 891803991590617126) (lf 1106053)) (node (lf 319523) (lf 864774695634042904) (lf 319523) (lf 319523)) (node (lf 127557309087940) (lf 1004400582834143244) (lf 127557309087940) (lf 127557309087940)) (node (lf 7315742763) (lf 129757338239064) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3309929) (lf 7674692312553558081592) (lf 1812045835)) (node (lf 15906201741) (lf 1008901980485435420) (lf 15906201741) (lf 15906201741)) (node (lf 8781650092566125297806) (lf 1044957719029415956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138555110105316) (lf 7231970428395444469768) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10134659219) (lf 119859854393372) (lf 8560280145480326545468) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8043600166933097791534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 1044957721042681906) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419804) (lf 846753701665669132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959660571) (lf 9297843639466133225488) (lf 8707908153360427843666) (lf 3959660571)) (node (lf 68723570860061) (lf 8043744299713359953998) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005126304) (lf 936857586962661446) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1157563659344150720) (lf 7453331363877431509012) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 9003074048749571244070) (lf 4630683653)) (node (lf 127005338443943) (lf 6862972505321892069400) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 1004417075508805644) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 1099008066416705644) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 909828285704781880) (lf 9887580933094851559428)) (node (lf 4362461225) (lf 1135012667535654940) (lf 4362461225) (lf 4362461225)) (node (lf 15101206673) (lf 936839988334166054) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 8707773004689676255240) (lf 16577781943) (lf 16577781943))) (node (node (lf 237589) (lf 1135014320159031342) (lf 8117513256112264724548) (lf 237589)) (node (lf 4362543145) (lf 8265069182209072152622) (lf 4362543145) (lf 4362543145)) (node (lf 51133398278219) (lf 1044940129259290680) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 8707800028486463782924) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127537679366701088780) (lf 7600815242275805528080) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 9298167939321234718810) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 111063492919370) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 909808494495481876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 1044928579018358826) (lf 9597689991)) (node (lf 57727112241161) (lf 7600923333064909127704) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027366541) (lf 1098955282677751820) (lf 14027366541) (lf 14027366541)) (node (lf 893033) (lf 7748299118475156291592) (lf 893033) (lf 893033))) (node (node (lf 11745239183) (lf 107212047613968) (lf 8707854095871248138296) (lf 11745239183)) (node (lf 133602945163411) (lf 7895990182247599030312) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241853523) (lf 1004403883382341674) (lf 6241853523) (lf 6241853523)) (node (lf 136905775456441) (lf 9003074032256896827400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 927848738507571264) (lf 1044943972181147718) (lf 12282159251)) (node (lf 106115288604825) (lf 9298023804341949300790) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369947) (lf 990895278490615868) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 7231871355800711905300) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 8043600150440423374864) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 1004406080123928584) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 114355115524159) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 1098959680724205588) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 9002857882564526833714) (lf 9740061023700435124228)) (node (lf 10994736881380318601250) (lf 9150593950447406153752) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 43435743043599) (lf 882786897200971796) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 6789203534629336137736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907356971112272592904) (lf 878301993096364056) (lf 909830484728037436) (lf 82209907356971112272592904)) (node (lf 7852236821) (lf 7896071247040891846696) (lf 7852236821) (lf 7852236821)) (node (lf 7852499013) (lf 1099000916034355242) (lf 7852499013) (lf 7852499013)) (node (lf 16980599027) (lf 8560036924712169029644) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107194376) (lf 1117012567442522202) (lf 9002956978249003581520) (lf 84628054252200188107194376)) (node (lf 103916399648923) (lf 8265105217603160948794) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 945863680263340100) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 801722103438393364) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 8043708236831480463376) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 1044940126038065160) (lf 14430101703) (lf 14430101703)) (node (lf 9076870068535266164902) (lf 122609640079442) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 828753596807315494) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 7748569350945473429542) (lf 1138823)) (node (lf 1876137) (lf 1008889885857382424) (lf 1876137) (lf 1876137)) (node (lf 127557309087880) (lf 860290892316508172) (lf 127557309087880) (lf 127557309087880)) (node (lf 15906726091) (lf 1044957723861254236) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3309933) (lf 8707709980683172020280) (lf 9597722763)) (node (lf 15906349197) (lf 864791188308672540) (lf 15906349197) (lf 15906349197)) (node (lf 6510223439) (lf 1098983322371915796) (lf 6510223439) (lf 6510223439)) (node (lf 8121147479) (lf 846751502642413576) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 878297596123529256) (lf 9003056046445689634876) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7084387489496965791790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 860290895269298232) (lf 6510288983) (lf 6510288983)) (node (lf 114852675792886373586534460) (lf 9002857861673805905932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 837748699420655632) (lf 1062970465587003480) (lf 14698111123)) (node (lf 8389107741) (lf 8265123242996786741326) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 122608834773062) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 8117414150532183326740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 9002839863767970807850) (lf 13221568645)) (node (lf 127005875364007) (lf 9150368770466037219352) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 105012756414476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 909391) (lf 7674476113383164837896) (lf 909391) (lf 909391))) (node (node (lf 1206980094170578948) (lf 3416479) (lf 936849883469054008) (lf 1206980094170578948)) (node (lf 385041) (lf 1117005965339246620) (lf 385041) (lf 385041)) (node (lf 6107586579) (lf 990896932522786854) (lf 6107586579) (lf 6107586579)) (node (lf 66528306077785) (lf 8707800026287440527368) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 83572884127876) (lf 963877534855512118) (lf 990899676335767620) (lf 83572884127876)) (node (lf 8120639529) (lf 9298122879135705120814) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439179) (lf 1099000916973879352) (lf 121510733439179) (lf 121510733439179)) (node (lf 9335178535360133824700) (lf 8707809035685718540300) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736230924) (lf 9297915697060171284496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 127558314950719) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 1004423676739420234) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 8117504222524730900500) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 8707908131370195288106) (lf 11208351879)) (node (lf 12416524455) (lf 9298023787849274884120) (lf 12416524455) (lf 12416524455)) (node (lf 15906611397) (lf 860280997248581652) (lf 15906611397) (lf 15906611397)) (node (lf 1990771) (lf 8707529810309797806088) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 9003074058645175894072) (lf 11745222791)) (node (lf 133053122240658) (lf 7084369471799921393704) (lf 133053122240658) (lf 133053122240658)) (node (lf 6241804357) (lf 891817740988891178) (lf 6241804357) (lf 6241804357)) (node (lf 141303956185273) (lf 7231790286609372577804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 1116999922857476160) (lf 8560226109981379395658) (lf 14429905047)) (node (lf 864792845495894168) (lf 8265105215404137693238) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321693) (lf 1062972120223285308) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 8707610881700160389140) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 7084387473004291375120) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 891787499385962504) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 990906273606893648) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 8707908119275567382548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325703) (lf 3473761) (lf 9002920932959310135346) (lf 92919001325703)) (node (lf 11745452171) (lf 819747494782369820) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 1004413777510744084) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389599349) (lf 9002812823478508863496) (lf 8389599349) (lf 8389599349))) (node (node (lf 114908697043081) (lf 963877532842246168) (lf 936852082492309564) (lf 114908697043081)) (node (lf 1387172460663029780) (lf 9298023796645367906344) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 12544308438262711205956) (lf 846774592856358962) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16846315739) (lf 6789203536828359393292) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 1135043458626453624) (lf 1098992666073038928) (lf 88520954912905)) (node (lf 102816351084699) (lf 8043708263219759530048) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 990899676537126980) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 9002812830075578630164) (lf 1056889) (lf 1056889))) (node (node (lf 4362346521) (lf 8043744265628499492880) (lf 4362346521) (lf 4362346521)) (node (lf 14430036103) (lf 1062954524547579912) (lf 14430036103) (lf 14430036103)) (node (lf 13282196222757368004648) (lf 1044957723190165586) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506485) (lf 7231970444888118886438) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 945847187119161382) (lf 1597587)) (node (lf 30239724216359) (lf 6715371531134182948888) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519692063694914) (lf 882782499154460684) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 1099000919389798492) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3482023) (lf 882806687940509752) (lf 11476787339)) (node (lf 96218744414351) (lf 1008908577555300380) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791076880) (lf 1004400584578973734) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 9002857859474782650376) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 1008913530189774888) (lf 8707755023276515573828) (lf 14161436819)) (node (lf 3825655833) (lf 9150422825756193669166) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 891817741928415288) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 8707745985290935238668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 981886983751221386) (lf 981863889643995152) (lf 1099008059235991640) (lf 981886983751221386)) (node (lf 16980123837) (lf 9298167932724164952142) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1044957722384859206) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 7674728321559367811092) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 7674728333653995716650) (lf 13221666949)) (node (lf 1035927981128999046) (lf 9150404799263056248856) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027415693) (lf 1004423672578670604) (lf 14027415693) (lf 14027415693)) (node (lf 16040943791) (lf 9002641686692668473352) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 3359103) (lf 9002947957855609290808) (lf 9731940485)) (node (lf 532497) (lf 1008926169741606940) (lf 532497) (lf 532497)) (node (lf 120410953375891) (lf 1044957720237375526) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943320) (lf 9002956938666584981512) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1677910035) (lf 1135014320695902262) (lf 8560280149878373056580) (lf 1677910035)) (node (lf 66524816023577) (lf 9298167915131978907694) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 1004413780195098684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 1098955282677694476) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 7895990169053459496976) (lf 221207) (lf 221207)) (node (lf 1153027620231151800) (lf 860278797419986952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1062960575552520266) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 945837291514511380) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 8117396152626348228658) (lf 13356032135)) (node (lf 128105521160359) (lf 9150512885654113337368) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970472298791108) (lf 860288693830090772) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16846332147) (lf 6936723444023752441864) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 878307490117713936) (lf 8117450201319434911804) (lf 1187857)) (node (lf 3825623061) (lf 9297978760649094119464) (lf 3825623061) (lf 3825623061)) (node (lf 5570600981) (lf 1004418177033715754) (lf 5570600981) (lf 5570600981)) (node (lf 1121531563521933496) (lf 8117234002149041668108) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48929945329673) (lf 1008919579315667022) (lf 1044946171204403274) (lf 48929945329673)) (node (lf 9150449853405433495704) (lf 9298276005921082507318) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 139103322218715) (lf 891820484734795844) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 8707628896098669903892) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 9297996761853464100880) (lf 1237135) (lf 1237135)) (node (lf 1613957) (lf 936823495659749384) (lf 1613957) (lf 1613957)) (node (lf 16577798375) (lf 1044957723055947856) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 8707628905994274553894) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342520453) (lf 3162467) (lf 9002947954557074407474) (lf 11342520453)) (node (lf 15771984011) (lf 1008898681950502940) (lf 15771984011) (lf 15771984011)) (node (lf 114912858267791) (lf 1004418175557320724) (lf 114912858267791) (lf 114912858267791)) (node (lf 1024117) (lf 7453313342881852227592) (lf 1024117) (lf 1024117))) (node (node (lf 936828446616682632) (lf 1116999920173121560) (lf 9002947960054632546364) (lf 936828446616682632)) (node (lf 31339772796967) (lf 8265105207707556298792) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 891810589130145842) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 6936804511016068513804) (lf 16846119099) (lf 16846119099))) (node (node (lf 6789122479188201341064) (lf 6715299469142098378768) (lf 9003056057440805912656) (lf 6789122479188201341064)) (node (lf 9224227824150619963546) (lf 8265105220901695832128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106389051217826615441096736) (lf 1044957722250641476) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056833) (lf 7674674278363839266836) (lf 1056833) (lf 1056833))) (node (node (lf 6510092321) (lf 8265123208911926280208) (lf 6510092321) (lf 6510092321)) (node (lf 13356277897) (lf 1098953083654496264) (lf 13356277897) (lf 13356277897)) (node (lf 16712016101) (lf 120959097602136) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 8560136018197622521894) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p40152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xebc353814b06254c3e2b487810b01470e0cc91c2a61b1e04292855702564b9c9249302a6174c2c26984ed09d23e82985d30b09c213747d1530b9f7e13d489644c987ae1322984d309200e13d47a9530989da13a47a75307829a4b72982c00f047d4c0e0f88387031e06c2980c4e1225d4bfe3bc856d25ee12cc4328867118222dc438885924ee06ec28352fd8ef2148c2ab92e725f707cc97cc87d03621f2640c87c8a5ef064c37684b30a694bd637a837a8b0b15a42c24eed9ea63fec0d28eeca5e7149c291851914c54bc61d7814b061d4bbe0f9855725db15a43bc92770d7e4bae43a88a79152229a973c56903e6155c2c04e3ba5ce38ec0d481ab1c6138ee72981a51c754ba62f18606a5cf392471a81a71d314b9602992e380660222970cfab227a135489a52df9faa450426f918c899319b426452dd8aea1ab41fa8512a5b732646fe84df1b154b667ce910509be439296bc2050305132608f84c88a6706442598532a5ab0f5431085b0a5a715c410287850b190df61d6837ca5a307340eb817ea59f00d40298088a59b08142c652cb8c1e02442cd8271110e1f9e40687e6a59329945d684b3174d4b1e08a84caa58b005400d8088a58700cc09992c18032022295fc053047d4af62b9857509894aee2f585e70ed54ae613a837aa56f0adc59552b587ae045426452b38dea0df2958c78707814abe1eb84c8a55b223c3d4c86f0f514aae2f1823a86ff0eb41bf52a9875a1bd41bf52a78ede19dc38942ad87620ab294cd29904e54a962dc85f684db0844048826ca247183c3089122a5470aa4950c6430c7e16c294fc0e512f509ce108809104e54a7620c841508fa0fe28e6c419239a10521e2c78d07894a6e12b8313048111e621b847908d14a668f687aca52f03a40758e32a52b00f409852938eae1d3437052918ee21c4a947c14d0a214a361d6865f0cc60e028f5c3cd0c2247ac943528b839a075c0c05289875a197c331837aa50f084404a8272904321bc4105285839a075c0c352838ba6010410d52818ba21a1a93fc72b0d1149f62d285a70e0149ee2cf85a10e01475e2f691d6a4f304bc0d852778a46160293ac3ab0f1a082c1e052738f0e1cd2938c78d04160f0a937c0cf020149b63c383c2a4d71dd41db52698ad21df424e8582a4cf081c1e15265879216f41ed48518b762142931d2410f061daa930c3d30aee15d41fc41898f1a062292fc6cf0dae1daa3f7c09504e1041645787ee81ff04140e880fea4bb00f410d459185660aec4de41898ae2082c2c84185830a073c0c444cd823e1332181c3a70605496e01483db00da49663d2881ca4af00a40128f18a4ab00a41ed525387a6016406d83f8a4a30c1c8eb524f8042476c1678312a49b074c0f280fca49715a42c181af249321cc923c8b70f8549161019243829a061a920c6f10dde16c291fc6190c8d48f61d5878b068e0f1291dc3ab078948e62e186d50c0d48de1038104891f15dc06d848ea46b205443cc87b10f148ce1cf8730a463052c1018345030d48be376819306d548b62b983ad0dfe1daa915c66d023e0b5a914c0cf040e03ea913c65d0b621a8c345521d8b36487431452258bb601341f55223832a00823d2c8b10f49486690c85c7219112be25791fe8dc7017c20a46df8dc61d3c36f5221807a04e290fc7070c51487644988af10fd486e1778f82a433173490bc64f2195484e1ed8629103e225645088948fbf484c3ef52158d62055c18948319062484e457881aa4230394742520f82ee05c40f4520d8cd61bfc16c520b8d62055c2885209906222bc3d652078d961b443b5520582da1b1c901c7bf10f622aa900c1d1039e0ab43af831482771bcc2a041358276004c09a51ff8ae216428fec5e304be0c2618491fb80b608fa8fcd1ef03d205cc09851f78c1a18a28f7c111021e07a23ead1ef0fa9123e322848ea3eb0ec432282aca3e70ec415547398aee191424947378e6e1d3439c51f18aee123a3eec5c70ba245123d0c7a10fb920b6437882c904b22bc41847938f2620928f7c8af111147b645787de9117209c41948518e1218a23ccc79910a1001e00380010bae0fa23cbc7971115209e3cb8826a3d7108c8f4c79d0fc93c8e3148831115e224a3ebc8b10fad0a9e1d882a69073101c1fe8f228f3b1e7441c51e78fae22c43f051e58eee1b0a8f1c8af0fa91f8e45087e2a3c317642fb51df822a04e23dbc877113e1eda8eec15102aa00828edc153029e00828ecc149028e00821e1c3ab0785475e02f823ea3ab200c46088b28d1f1d543a8827705551a2634785a10d112d365a6833306360cbc56e4b4da3aa2d3418e8af4a3ab0c8419b8ad6a3a747448e98339064228ea8e9d1d1169a0c7c52a51d186660c6c1988a3e94cb1494291851714c9473e8e784cf09c642728e7d09f09ae43028e6c4a107f13c1678280e51d0d472e329865121a5472608991c78cc60b5a8e2d1c5238e417417290bea38f0bac16e907ea38b419484782e121fd470e3aa874d04f60dfa8d9d1b311be470615b8926a37f044c01085af05b146f615a91bb857e26ea8dcc651236f194c88a51b586620ccc47f51b3856a0afc46a51b18eaa1d4c02b805b03d146be15a82bf13892eb65d685230a322e825d6cbad0a2e2e8a8d6c039027146ae26884e31f8146a62d7807b00fe00828d3c1ff076d) (q (ReplayFast.packedGroup 6 0x4f4e11a93d1859600829e7c259054d4e9e0c7838f274d4f36103926ca797219c41f53c98b0a4cd699a816ea78f1d3c3ab8734a78b1ed444c53c38f0a1bd439a53c184b64cea9dfc6a90ed54ef637c837d0ccf199c3b5533da67a119a9ddc75105594ee640a88790b094ede37e837ea76b197434553b384ea4e1c0ec92a8a76315649d7c7730b054eb63c3931ea75709d43a6875106fe07649c353a9a70e1d641bf53a78dd60db29d2c89b10214e8e3c69392a7431e342c6536989424da29cfc585266a05b299fc77d267e49a29a9c7850ac64d4a9b5c5630f0a4daa9cec1df02fd4e6e1db934f02d94e668ed8314a72f032c23a53958dfe15129c9c203069e48ea05fc12b02d102ee05f80bb00414e468ed830e810302049c7c20101f54e360a58312a6ab18dc9aa538b8df206541688380a713033c9c3c27523e54e163e287bd02d14e0e43287c08f9b491c3e653818e2a22f63e488bca6ff021407f537d83a2077c0c0537b82960c529bcc05304794dde11e8316a6eb4cfc2c153738bc608f29b8c5630b1d4dbe31b8472a6db1894234535983e64d629b5c20b0b194da6213848ea6cf109c9b2c19d0dfe150a9b1c12b03614d863af8512a6bf0304080535d819e47ca9adc03504354d66934924903654d5e91a8582a6ab031c2395353841212b42c75351806a4bda9a7c7bf10294d360c886e9269712cc29a53498c8a47ca9a3c5e3257d4d161cc82d8a6871ba429a534183be061a99fc7152647226c43943c587560f123f3c20524ed1f4e3f387d2a5ff00f497bc5c7043501463cf8870809f013c02881e8a5df170430352ed8396221a970c01701114b2e2e092e8a5930ff428952b987de144a951c7730ab2160294dc2ad0c86181a93bc4a923fd49ae405887ca4b7047c33682d8a4ab003c927c0190271492e38985bb0e290a961d882a4a43f0844965447987aa11e2909d29b047948061d7924ea3d70f2490951a78d2e4bfa464c52325d9231e97992c8918b0ec495148c383e6492a460c3c924b522de29192ee916b4c2c97045338ad614ca458c77924ed22be2dd921e91530eb499148a18ad64bda44fc09523d521ee1d892b88b230af42c843a3874649aa437c3c924a91fbe30887ee90d7074c900426f842209ba138c21104e1160e2b4858287cb0f2c1f243eb87960faa182c3a7060908a61078228844f083c1134225841e0892211c3cd08450c061d3830086d30e941b442c984260b2240cc3a3234d0ede1d183b687b70f241ed43e787960f9a1f4c3cb07d10fb61e583ec89770f3c25d44738ade11ca298c56b0a611f3e40c87ce902f206440b480b9032202a400c8191001072e43d81ca8f8f21ec3e3484390f6210a406c87b10d51efe43d87be801b203400647b5901a1ed23d5c80d0f551e6e437879a8f6721bc3d9489d913e2272420c89f1081215645488548feb22a43fa485b9152216a44dc8b71169219e45b886690a722dc4294805916e20123f9c8b70fe5220e46088828f3f23043cf48659182219242bc8c110ad20f6460883c9007230440147f991821fe2431c89b10c5211e4508846906b228441a47ed91421fb23d8c8a10f61211645888448fd722c43f5487f915e21fa3c8c8af0f21212e457884a8e9723243a548bf91861d2a443c8c70e952216462874a910722fc3a5459b9106166a440c8810b3521fe43f859a8fa7221c2cd47d1910a166a0e5c7d103951f3e3e981ca8f971f3c0e5479f8f96072a006c79f00191e6e3cd800c8f2b1e5400647918f2200323e1c1f30ad2160c43988b70f86063c0d888b50dd61c4c43888c110060b9c1b5533d886e11dc2344367874a0d9a1b5c3a506d50db61d2836c8a6b15ac29a45038ada140a283c56d0a0d14162b6850488e315bc23844758ade11d2210c3cd084110961e68424883f0f3420f45818ad216022bec5690af915fe2b4857ea35713ac8d5530f83fe4c3a97ac3ad25e904ee2b9813aa59f096496752b187564ac21e2c20b07894b362b892cca51f15d494752b3875a4aca963c3d7258d49462f69250a4d307f493452878c224a1a937c20724dd133633684cca45f0e949175225879648923eec5d30fb90aa61d882a8892715dc249453d8ae614f221bc3d5086d12362bb848c891715dc24544918aee1242188c3af06210c561d78314862f0ebc18b44c587ae13121c0c3ad07010dee1d6837a86f30eb41bc44c787ae131a28ac5750a29144e2ba85128a2315d4288430f875e0c3a189c3af06251a3e069868e87f30f4c1fc44cb87ae132a286c5750a19143e2ba850e877f0eac1df43c187560f021dec3ab077916362b8858c8a8b15cc2a245418ae6150229fc5730a7d150e2b985428b1715c42c545898ae216222c7c5710b1d4c5e1e99316a6230d3498852bd87ae4af299dc5d124b9482e2ba920aa42b0ebc90a53398b861a1a99bc169266b21d43dec8a90f790aae11c823f0bce0aaa999d1d7047e178c20a53318f8206c2997c4ab01fd4cb615380d7019e02223e6c7cd03954cae9848f59205213ac80653298b86181c993c5a70d0d4c9601f813090bb21ec42e47fd91521ff2991c27506f14c8611c823b001e167410d531f84060f0a98ec057262a08f298dc5eb0bc61b6a98cc205030d1b8e02986e2854b1dac15281e8a62f017c2f683f8a62b035c0698020a62716a400d823ca623) (ReplayFast.packedGroup 6 0x52f64fd898d0a3e280a662c3af07560d5a660c2571a5d32ee3298c40996f0ebc1d88cad8bda017c1204ca58bae0f92650c0950c22109264ec3af07620eac586832d1461314e330868498130eb41d78bbf823e19b416d42738eaa0ebc3b183ab297a09cc6298c09004a2efc131826719421b8404391d298a752f41d683af052a0a446608ca5196e314ca258c9d05ba3312139c2731976330462994bd195a3316a698ca0995b0eb41d782df05da32b265bc3ad075e32da65dcc53075a0ebc1498ca5196f0bbc1718cad998a327464dc66305a909ce1d683af289632741398cc5197609cc66283af075a512c64e8cad04e633142dd83af075a512c64e94bd07560e843818cb70522326c604860f012218a444b87b3016603945df826305c2328265dccc1052632b265bccc5050a32b61728ca49957024405b4273a97a07840e9813504e60d540c383550eaa1d8c13386e084e700f409c801d026a32ac13985d1075a52f41d886890d1616ac1418c9b195a021c5df4cad995a30240488cb381ca02ca656ccc10eba1d54148873508a619446564cab852a30241448c9b01220a4c6528273297a1d543b180b7016606ac0728cb7177e1c9c13182670dc21a22139c3af075a512c64e83ab0f5a47b46598ca504e633041448295193630241b2928704da32ac2238cb703560ad454d427399661eb48f68ca5075e0eb4a258c9d04e630241438c9b06ca4a1c65594d5075e0eb4a258c9d197604d2a6ac6250eba1d54224873484e732941d783ad289632741398c9b007a04d409c801d29a909ce1b2860f04e553562e894bd075a0ec414185ab0d160d54a664cbba97a1a241aa82dd194132ce1428c9b0f5a47b41488c0901220a4c660860f04e2535465094bd03c207940e983ab056a193c15b8cbb04ce2efc07d8cb3030e058c4c154d585263304a5e94d384ca193c65d54d18cc24faaa67c5d7008e0faaa66c1e103a65322a65c5d7254953260438186a98f045409b54c588161b82a61d4bf06b1530633092c6a97f1d543b186d8a97b52d464e8755075e1d8c1d594bd198a0b9c1708c53194249741ac85ff0db152f6a5a8c9d03c2074c1d783ab26761744629821b05be00d465094bb83020d5aa5cc035296f174410d54b5875a0ebc16a82d30b42004c10d54b3875e0ec40298238a91b1484a4654b187260e8aa57c3a50dd6220aa56c7f9101d19ae26085148ccf19ac33354ab8d320b141908300a9531bac38a541380424c54a0954a7a3e60ab413c822f0b6152960e891f0a947160497586c8a94305340c0549f806a0082a1fc54b0dd21dcc0f993b1072e50faa4ec0a1012e118aa4dc203077952660ce86ff0a8151063b99440a92f08149b8c78526e152560c786eb06d5524e1ce92a8a923158c3c28633073a1cd2257c209095d46c63a891b1055952161a89484a91f15640d9548d82861a5c283548b8ffa201aa44c805117d521e9918716a90b1e2c91d5381871e4e023a3c87510ee229c44e86c70e8e19529cfc32d273d0c1619681410d320c12a41d48321a61aec8d254838d6e1af486b485d8d2e51e4455887910ba16140dd8506a9034e3411f547f8c6e220aa3ec1570a2951ee2a58a1aa6eb1ba49ba54798d2e1b0a9cfc141273d51de08e811903d14e7e3bc81f90a524e7aa3ac6e90a9e4a42a39c1f707261dd419883b6a8e310b42a149f393e6127424d8b9c93e7280c24b89f2a8df191406d8490a86b0514a1a546d900a20429fdd3fb07b551ae0428102a8d30c6c4e941658cc61a2a071c1910aa249e2028c5690a3e050c028858481c3063c1d281ef01c606b407080e50f961ef40b240e38f8a1f043de879f01c60592a2cd459032e0b4aa33c5c90d0d51960228228a86f1914a1b546383be0c5aa2cd22b28b20b52a30c12903da06c2a2fc6e90e29517615b8a90a70b4e140db545ba83a06c2a2cc66b0a8148363ab920d0625515e0a7830e9083210443b5455861e1aac16c5453858a48baa28c2c506d5510e2aa81f92885513e78b80e51d3d50f60a2943ca89b1fd4179544b82260b4aa24c0e504c63a7aa23c1570a2551160a68512a8871494a20c581287f4c8c389543d8ada0e9434f82c506062006400874aa6eb1dcc9ba543ba62a0ab2a1cc3d707aa14faa1bc0db055950d634f8302a86712a40c45431885e066c2a1542f803204c2a14c427285150b633f812f1fa950ae0cb81e8a8531d343a88543284f07648f854258cfe04bc7de5423868648ec3a78751281150861cc9270a83f22f40d9541d8f8e20229c0c18f0dd64e040d9541b8f7a1f2aa0cc5b907b5505e45e8712a82b4e0c0d947c38ab21f0aa09c27723e550460a692b8a81f0b0c189540d83b2150a440c7971101501e11582a9054e1d7ca03540b88761512a04c22b055a501e0ef8314a7b30e649ec540584ea4d2606d9348a8070f6ca00c0b30f6a208a9ffc82307b54ff63cd87e4a7f717dc3cb881ca7f30a148f953f787de12429fac27d06fd4ef61d693bca7e700cc0278020a7e30fbc24553efa21a3e5427a90dca7db4c8c2c053eb8b861a2a9f4c3f309194cd60f9852502564cd497352238332488a9f3c59f0b561a2a9e8c27b27a14f968ec91db06b94f8e09581aea7c3219c43953df83664f763e38814a7b7171c132925ca7b34eac13a83c3039a07449d453d78eb24e1a9eac1d10785))) (q (ReplayFast.packedGroup 6 0x278a712c76503ce15d42b385730aee27b44fb89bf139a27ec31b82ad270e1a6410e89d9100352ac3768800997f079c2b88575197e2dfc15d82bf15fe27e4673c0c1010132fe2bb85710aea2e4431b857317421d4c0ea8567068a0d4c1e1839916ae2e9c1c18b6f0d321ddc376948928a52fce0f3857503aa15dc24b849d17e627b2622c1e70ae215d40ea85771722126c4fc8bf3810603f2460cddf0aea15dc6228e1708ba11647128d7f0b7a125c24e89ed0106104c98b8bf3197e01144604c458a9215c42ba85730aee2e8424b8b8e948b15d46228a250ae2298c2bb8a590eca1d4c24b877d057a0acc15d898714662944933938907060e7c5228a130f86299a622c76503ce15d412b8263197e0ab45f98a332a220a74622828719cd544605581e70aea075403180fb01ca261a61dcc3b2a2e5442a8cc29d044d545e268950b18695456121933aaa27173492e5511987613ac603550b8aea15cca85550f82264a52a86c6612579542e08a84c6aa130f5c2664c278b9a4d6a605cc27262e302aa83c7730e2d541637f819d06fd540e1018353247522c62b485550cea22c4a80d2eb0d8551ee50a947b142d53fe1a48314849b1af412685f6a9a7534ca5e54f3809a089aa78c5e328f9537e379853ca9bb169c11f54d9812602caa59c0930c1a108aa3ec307047d3c8e37a87309c571f5c3ca4dfb860e0b5a6f0c6b128f936fe1fc8055083136e6049860d1e46108a6d0c27b03320de26cec537258d304617f8c109b1f1dec1db8d8d98061b0a68fc79f101d336e17f8d30989b17243464c3182be01c2604c60f0c51300e40b88ac8f431e844114bd9848a2f625f7cc0917ba32ec6018bef192e137c6fd4c0397ba30c41768c0305220bac6334c31a96a30c45ee8c4d18be09943278c8a989b13d460e829105de34e2618ccbb189a2f7466d8c3109ea3242618cc09052a13746184cdb9a3e3072626cc4d052a38aa66bc65705a932ee1d683af19352fbe16194dc97bb0eb41d7944a97b30a741da82c09783024c297842486bf02dc2a991f684e7183c3068ce529b236e2003d4ff04e60d7c5e08007188252cc0128bee800f193c0034bc1800e0d7ca7f8bc117b200a43278bee97b32f740034bc1a96609ca003c35f04e652cc0038bc117b232de65b8029004a307265bcbd1005a2ee25ecc273296653fc2268cb717b22fba65bd4ff004a32ea5e0cc47004a2fda003c00329fe09cc65b8bc1089e111422d8de11b7e38846d0846d000e20a441a84230c220a1c6744bc184e652cc5e08029052a2fda5e0c273296653fc65b8d8108aa104a1afc35f1782335c66d8d1f852a360266dd4ff089e116c6f086531c41335e5e0835f17b93276255810297bb193ca7f8d7b089e19446ed4bc19782090c1af94ff04e632dc5ee94b3193a35ec6ce8bef1c42310402380e50ca2376c21c8db9012602cc3d787a500dd327613994b304ae090c32781e503a603ec1398cb71b422fdc62385d7008e039403787a30f260fac27e86531bc234c4a7f81e10eaa074c3b184a9030e1b8470586bd29792f761af8bdd29fe0a246698ce5089a194c66d4bdd97820d7ca7f8273196e52cc5ee8d7b1b3a2fbc620844d088603940488ddb1b72536c23686110f5a20942114bdd99ae113413994b304862f7464e4cd784e652cca7f8bd129e23074072888f0f66536a64ed4ff193a32ee65d8c2a993b2f64072806f18471e9c3d894da97bb09cca598cb7184611345ee4c2397a2011c6ae4bdd84e652cc65b8bd9008e194c6c74bd98ca62f72445c88b08452f0613983b1075e4c821afc27329660f64a7f827329be0d7c5f783db1036208c8f687b50c9e194c5fb8bdd051210f422a8bc117b22ee4308809501660adc138435f84e60ebc1d88d1f29e609cc1ec94ff29be21bc41187b5196e0d7c64e8c2319ad32761398cb70512193c6d04c2384e632dc32786531b42363c21e84551b1a308c04a8cb286bf53cc13983d929fe537c437881d0f2e208c3d58cb7008e532ca74806f02b20adc15f8c9d06bd53ce13983d929fe537c43788230f56206c8f68cb71b3a53cc67280470422540403780e501d631046ed843f1b720adc3f7550184e60ebc1d88d1f84864c82660c2b7057e28c21afc35f1982104a1afc27307b253fca6f886f103a1e5c65b83af0756347c12b835f0d6a532c0728c40998309cca7f83af07621154a808cc1264154061d783ab299653d412b86b506bd53fe13983af0762096c95554fd8cc216c2a7dc0910126334ca6c8d62a9f318443e992868fbf1f7c1ed54e7804a539aa78ccb71aba175c12b8d1b0486537c2fb86b90c9e53c46c04d1f9a3e304402394e6a9ef1ae4a6554f58c9e34c2a79ccb71b3a52cc5f78047005207940e983b107560f6c41187ab050e310407d859129cd537ea6f83af0762095c99054dfa9e635ec2de8e211a5e537c68682dd0526354aa79c3af076216d42dc85b71b024c84a78c2571a360a4c69c82dd29b952ce12c94b2a9df1ff43e554ed828651e4a75d20302d153a60238070a9cf039403754e581ca1e443d680aea9c7198495a542f801e50baa61c3af0756530aa70c04702ba01c2a6fc3ad075e0ec416a82d30b4e006412054dd875a0ebc6c38c9b19f5536e04880b2a9b30eb41d894d78c42029c1414881910217daa6ac25724b9534e290852913f1) (q (ReplayFast.packedGroup 6 0x15dc6c294f90bee1ad469e8e2f0ba21a2c2d584372a4b007409c4d3d9a7a383aa7cd50b1bf2090c99d84dd1c5d36962ba85770bb2175ca924ca982f604da647c2f518f71fd44034bf38c9e361243fc17b026902c6058887f18f600b45f98457099a1144a994bf3899a009401680ab0c9e542c6e18df91b0a2fec707844b07fe37946d28c8f09fe2fca63dc87f2a1654b463d8ca91bf2134c70751bf8f4e1ec40594d3d8aea15dc35b92a529961764a924ca9816221fc22b84cd18f616dca8580ab0eb6079c0ee95311ace35c46b083cd0cb200f414985cd1a7a0a24054837f19aa084430894f90b360d943f18cfd0fde044c8df82d3053a086c1188ca8aa63542c26e84e91bdd38a62368e28aa5f0adc58b4c7b816221fca96952f08ae31ec6e495311b1554ce3298d6aaa63024c26685b918f611446f483db01d25002a97d50b099a37e43298de5089636142688e0ea8070394a01552d8c9e1332687c5710ae6343c40f552b8c9a37a2687c8951a1e18a2a94c5d9008a093c11355278d7a27ca647d50b1bf215d42bb83ff1b4a383c647846d09fe2962a92cda5262e330a70bc5710ae6385a63dc5710ae61c9c2b2487f816221fc63d951f8ca6133243fc4cd08a2547a058c0b110fe322464c952189ca321243fc0b110fe542ca9084cf09ca37f2a90ce1309b237ba6b0c5750aee17642eb8ca9262e35829ffd317082932e62ba8577196a4c5c6cb4c778aea15dc66393171b5121fe0588e1f2a1637cc2698e02896f13746f944b58aea15dc2ec85d706bf32e498b8d9a816302ac266950d18ee02c41af83cd01264ffc6f98d790b7200b423384612a4a0f6c40d88252a42109425a84b710fe1e442eb95271b3554863089520aa4f15d42bb93171972100c0228becaa4b0844a90c28919c54ffe1af80930156119c9ff95212a47135c2678d74aa4354346b885b9005a54845f153ff8126543429785511ae216e495ec02d17c702dc3da93fe86bf54346d68db709ae359a058d50d099a02c4226840907f6548ca86857b06be133c446c64f1c1d0d7e6fc8def17c6364c2da8025008e175ca8a835f105222341f5435f906a0d7a446c7a7111a01c429085f686bf1ec41af457b8c9e386a058d50d0ae215d42bb95230162380c6f98dd90af64af41ff8d9b09fe11b45c852bd9bb202ac0f385710aea07542b980fd17da039c4ff84b313f115ee6ec8e03015613340f381e30aea07542bb85250a2e148c2bd8d9b262e0ffc65c80fd17da093c07389b1130e27ec1aa81868af71d4c2ba87610aee0f84236841714b22e4c0bd86e08163543426695251bde37342bd8dcd012602ac0f3857503aa15dca93846d1b264c5c1ff8cb101fa2f8c022824f004a039c03792bd0f4e15443d880b0aa4f15c42b98577172e154455a55258ae215cc2bb852f099e3754a9280e717d20ffc6cb846d093a2e5aa92c0ab03ce075495e80fd010a4cea95ec5710ae64af42ab89feaa4736b46d984cf1b6d54862b885730aae156c3198baea57b15cc4cf4c77aa1a322463b8c7f0a5e4af4a8fc64f19294af695e81ab052631aa95ec5710ae62afc2aa863315810d7e44a835e9c13044c16c435f81261834212809306bd37de131935a94fb229c44244cd899a056409a8a7c991f13fc23692bc94fb382453e950d1bee135464752bd8ae215d42bb8525172138a602685db07d1377e2ba8573098e4af400c85a724c129f67148a7d1bbe323aa8ec835296529f6714950b14fa37da6cfc3c306c12e1e97586c695f34cdc2c0480180aa4982266caf9099a37dc4008e2914fb134c70448c78c1a14bc20f44cd8ae615d44008e292a16323c1e884cc900329f470485cf118e20040f181d509fe367c1ff8181030e00fc5c3924f24c12e1e46385a70d160d5499d4a6988a21062266c4cd14d12cee5c382b5167547ae2de91eaaa374cec2e8803d0ea61d842b985770272007421b85ab0d160d5437055178ae615dca88c0a70c4210daa3dc1131c4b198c16c4e178e561592687c7030ac9231e4638e0894d30b9c68748c7918e29f440084b30ae215cc28b8a68918f1d4c3b08e170db2323c463950b1bed231e2b885750ae6231c7044e179c52377e2768e089b7b4e943884d7f8aea15cca844ce7822604da65fc6330e6929b6a3d8cbf14d215645364cbf8a9a154c5384c458cc61a325dbd23b23a5230618a82d4900320042b885750ae62edc70b8c45197e2e84673950b1bee14bc26b8dbd1afe10e44604ce783c607540c14cbf9c2e15d42b985490aae2ae2622c5710aea15cc530854914c52ede5db8af99afe2be4647950b1bee134470448c19bbe15c42ba857717e623045c8849b018227e25dbc44b08b2377c5db8bf397e631125dbc5710aea15dc52c849714c52be627a84df1c5229f6a868df6948b1ec43d34801948a2edc3a981d5197e20041a783c307320e0c1cf8a7d057a2edc65f8801069e07543a983c307320e0c1cf8a7d05660d4c1a2877d03ce3894255935e94fb1df42ba857715f22b9453e8b01092e1f0a400cbb703ce15d40ea880119ce545c15d95111361545e2ba8bb71002339c0f381d513c65446060808301f5339e15e82bf15dd200665f877d0eca079c2ba85670ae615dc1aa834919ce544415b82bf164a2dd45be8b8116920ab49c386370d3208744008b62aa2315d47129489856a) (ReplayFast.packedGroup 6 0x3e9caa48fd89f77194c3288fd69f733eec3278fb8ab3f04b4acf52ed8d32050497655a78ef207e42948584ab4b113c08155a38f521f92ad0d1e7044d20b63ed882d244952b601491ea860b0c14a5683b6ab3f19ec17d559d81360a9aacdc1292b334cdc2c2559782d206fc0d655958ac61cba987d1ef026148d6987923510314ee63c093b91031564e956806eab230b0c178558f840e48eaac6c6b9233d562e2528102ab1304b40b4538583da4e125c3cb870b09561e11594feab0b0d4434455838f621f6205cc6990d8d02d605c800301695606014806f2aff4964437557da5d61612766d02d048e3b32abdca7d0d8d55e606782a6aaef21dc44e8654aaeb19dc1999098aae700a402295292ae3330c03747a18f420f6aab7cecf05de395a66fc30719be51f2ab6c12f11854fee2dc93faa9db1484a7654a7a542529a9e4c1f92791217628e885c80a307e402844798c3211e2900c5af2401557e354955eaa371524a8d554f805a0f6a458c76f11614dd62a59374a91f07cca4754438ee6510aa16c55b2859469e28e91a68f870e343e152f38bba553a532d2f314c9547e2a6951eaad716f48fb51b181ae46c29a6c551269914ce2a88532aa97054caa554ff829653fa335c6a90cd552561c79494a9231bd4a4853b183e64ec2ab4c20524851fbe10887ee90331e0440c5531894654c2ab3d047053a4062ab2c1cd03b20402ab1c5b910dd5586048860f04e1557e2d791dd00420fdc289555da3de04e2aadc42b01aa1232a23c6b1288d55662ee85df0ed522c629188b0aaaf1a64181555584ea5412aa9c583108211d2aa8c619086d553e30985c10b61553602c81e8aa9708c418a4e39aa9603ac0748e38aa973ac40728f28aa9313bc27a8fd0a6a3099c9a85547a67649742e394c2aa8b199c16c48f791ee16c2aa1c1f103f607dc4bc54198a3a5062aa0c1ff03ee29baa9fc5690ada2e9aa9ec12d143154ee29285571f9154e6097812d141d29965328a6f14ca146c5d35537858a0bd2a9ac39f279954ce31e85b0aa63157421394290b1e07340e885430eb247c2a96c0c7093618dc23a53a184164e82a95c7830db150ae2b9942aaa071e2ca81551f83225382a8dc51711424f842bf54f983e606c2a70c1f3036551e6193832514dd50663bc9478a69f3724a8b8cee9c1f0d140c14de5914e1b0a6b5c6630d0d355e2e88257043532e62f884b7196b32d465c8d569ac3168410d4d579aae362c2768d749aaf13d42758e12997332e465a950d1ae213ac6f74cb9996a137c26a8d74996b35ac2048cb908ae355ca868cb509aa37343268df8996b335465a4d579ad6102465c84571ac213b46ea864d1c1d32e665c950d1aae387c2768e029ad731dc1f085f11ad6543420b844b197332e46f984d51c05370e01394e09ad7355c6b584ed1c0631dc1f085f11b7f112c20b4d6b9c3e115c2258d61aa5638ba6abc4f309ce384a6a8d50d1973139c26d8dee98ef17c425b8c771971351627084b69817302c20a4d3d822604e263bc4ed09aa31da687c123096d335612c94b8896b12d466a4ceba506105266fc01905ad33562eb85d9197132c612b928298ef31dca868cb09817113c20b44b58bae17646058c772a1a12d465884d11ac1302e2f884ed096d12d62eb85d90be2543465884d5099e02c425a8459181532c62ba857719624c5c6c94c0b8aea15dc605425d84ba4afa661d1e30f4530be108829d0fdd2fce3d5882e96370c1c16a44b797e62c6c25b845d096e2c6c6178cc308a6116499d81350aea15dc0438413262e09a2661cb1b096e1d4c3ad85710ae61594625c2910e6130ee6df840e985f12dc58d813508b2114c59dc17b08312c6e25b80b11a1e30ec22b8c20896f02c4266875b0ea612dc58d87350522312a58dcbf3096e02c426687650eb6079c2b881dd0ae62cec66f8d0f05220a1c8f9837f185e33542e8947b29aa193c70d8cc31aae33ac689829d06ca2c6c2a58b1c9a1f312c2664cdf899a337c625c64f1895337e3b087530dc20a44617868919ab38bc70f870d1ab530be61787070e16312c1488d56985f30fc70d87090522354259dcbf3096e02c42668b3b185e15ea59dc76503ce1d4c0ea85730c9e312c1488287078647cc59d4c2f8c9e194c6258de5087e542c6174c9582d24d3c1db4c2f9b8614bc6fc4bf3896e54b464a44b78162547c14a8c3b1842113461740b1816212dc21e844317e61334016953297e715cc2bb8617086e022c221843d088e1334a8f8dd91ad60a4ca0c8d4510461ed40d580b6896f12dc64284b701622fcc64c8cd509ca322266acc99088213a46384bf3816212dc5f9950d18fe11042688c7097e712dc5f9950d18fd2fce25b84cf191112de2668d3d016254c425b8bf30c9a10ec6b54bf3aa2e2fcc01685b507b6183c6874bf381562fcca7c8cee97e7542c26e8cde896f54c4a8b84b719c63354a8584d719bd12dea9884cd17e61334a98950b096e54d4a8d84d71bf954d6a8d8e1e896f54d427784b6aa6b183c10885b51ae235846bc83cf0e0e196490e5531aa3610e4220950b099a54ac3268dcd09b2376269ec0b1099a325469e85b71c5e546ea8d8134a9f3385c14c4d3d899a02c469e802d29f134f626680b11a7a0f6ca7cd4f91b0934f669e94f98872194c6f24da584864a0a69ec81d0f2e325401e8da50ae6)))) (q (q (ReplayFast.packedGroup 6 0x5bb69468686add719ec7ce56db865a5b6ab74c12b0ab61dcc292969cad63073cb5855e9867e57a2b73d1d5295157a629395e8ad6704a40f6876f2d655b760a096dc917b1ba42a9819111795b963f882f2acb719dc3bc965aadc3265c4ca86eb0d325b82b71c5292d695b86ad88884a8a74754a2956df90e606fc92381aeacf7050c34b8527067259eaa75d4eb0d8d5b6e3b796daadbb149cb3d56db83da149c09596b38cea5afab3fc1ed2d651fee0a0967f2db6265caab867b025a1fec3f99536adb759fc1628996acfb149cb3e56d983e6063cb09926b06cd5b5e3ac87510e62117439956d582825a8297ed337037e04ac97e55b182821a64ad856d38cf65922b68c2c305ed5b3e1c880e2ad9b044c8d656cb83e20e441db56c9897a19bab63c5230aae48d61999234ad8b169c2d58646ad871d0444d92a6ad8315742a055e9825607dc1ca855b0746204c40a87bd0f8e57a245ec1b1117a4a9ab5fc1410d32592a97cc78106624be2b5ec1cf0a215aeeacf8812ad730c4c188815304795ade0a0877315f15ad63b981290ab25a72b59c12929d55ac60ef8100ad471d643af82cd2d460c5a6c6c33f28e619dc6c652f987224be2b57c38b01c15ab60e683c2acab156cb2a56ab82824cdab53c76f2d4d5aa61208268aa0f1604a20887510e61d04453889b0d7e193ca8354ab858a21d443887fd100652ac14e8366ad4f07ccb4d56a5831e0e2c93c4af983f21494096855515f15a8e0eb8380ad431df499b47bf8a5207e40a087772b6a04a432987bf02d159f60a0967cad3f4bac362569b872e5a6ab4ec1ed0b0221d443987bd248e57a6af48168ad37156433b965bacb61602b4cd4af0dd60e3cb4bc8b30e255a562b6934d0dd2219c45f56938bba181ab48c55b2d1f52541c7818f28b54be60fc8129266e155c97381bf25f154ce3209532ad13149c3bb9688ad1b04b4b45c67b1f155a260a0832d2cf93f167e284d11f515a1e3b38765261d5a167c496838c9e3e1ab40cfcd0c9e3f2a105c20b290959fe0a0869903da59ea64ac1f7192959f634c967b825a19ecb25559b828207e418f959aacf3508c6f04c9582520e4464a5677807204cab3ac3550ea21d7cb3756738ce21b0ab38c3d707a61432a11c3d70cda16c2435c343284608ac435566f8c0a1b82b36c32701714cde29281f902564cdc97341938dda064c29a566ba3ba144a364c6610d151b16364873d0d894dc62549370acd30d24120566782964e340bf966582264882b2ec6770ef25972b31c1f3133159862b085429bcb21d433d8de4acbf22cc953565d8afa596e43a8873114e226c3618741254d586628996190a1959660fc81412c79379634c8de4acaf1ba40c896558e26594e45e81b095af050456b56518dd60da29f6d3ed2951588e33b9622ac9f1ff4181564d8ba617448a3564ba9d61b0ab24c31906861b0c34c897eac8f04a4b1a56458a521de42c2564390ea590642a84f8ac7f007400c80dcac7b4cdc2bf563b8aae07d419c8779118658e60729334918704a419c85290ef2230cacc563782ae0c5a0b3c129072e4ec42ac887510e61ef49238167037e53e2b1ac3972bcd58ce9f69506ac631de433b9486ac5f051428354878ab24ec41cb9486ac5b1d443af86d8ac5707e42c28873248e04a4acc93c9037e03940d652fba5f6160ab14c3470db5589e0fc81f51365589602394cf17e601bab11c7110e821b0ab10c82d29e51efe3df88ab0171587e3b985550b0158762ae8588ac3712cc283561982a2132a461c1bf1185585e0a095568f2b01bc3d28794ac2b150c29e8197255d4d5e3c093571031584e3be8584ac231df42be560f8cf61b0ab06c77d2aee1612b05cec10c9e3b0ab04c3ef0c8d506ea0d8168ac0f046c0f45567aace1944815829d20ad4e7e24b939ea1a31c3438490d0ac0b3cfc27a8edca46b0e4491a43ed8bb60fb2b01c19d032a132a8c7c10b231d480e3d4806e82db05b490186c2ac030a7480d55ff82ae0c523dbd1ed2ac103be3db80eea9e7176ca7955fd839e144aadbc11b2b6d57ee6619528abf307c41ca83a2abef08242568100abeb10e42258542abe704bc0da41b9abe206d60da81b9036d57c633b87710f8a1f1c45388bb254e1c5c3a095e4abdf151c39a41bb8cee4ec497586c082df1b2445587bf02d705bc0dd816aabdb063caf5c12f25f957a60df81b0abcf15649d89249036d579632786c0abc719dc0948f9cabc31dcc3e155dfa62e494c15355dd80020f6aaedc5450ac9576619089caabaf0c7c56b539b8ef64e6aaead5d506720c844bf55d593a60c7c4c649af935e574e24b89b2aba30ce451850bba39642f432790baab9f573c74482491cb9573e12a82471fe14e6e0fb939aab9b158439755cb94aa14945c455c9833a0e02ae3c05f0479496692c8074854b1d643b287510ebe47f415255c5938a25f429489c2ab870114ac055c18fe61feaacec0d32b390c163bd81f70609300e1db8c030d8d56fe33d812d0a4e3f3aa80c6772a0156f60fe95bb8ef21a6433d9501aa021612adcc699116156de1b782d8ab6b07e4294869902821de42c288752b631ef43fe88a72b6156ce8bf864f230156c6aab816905ce1b0aad7c7a300dd56b63279128ab3f1fd4acf4fbbaa7204d47dccfbb1f7156ae1629556ab2b1d643a89594a2e745cc3279174ab53) (q (ReplayFast.packedGroup 6 0x5aac4e957a3aea25d8a077c0ef0b055e863bc9799856e12745058a2f0f8628e2bcbc135025a19ec3448f8aaedb0adc24e8a912c8e2d02b8ac2b7162506ee13281bb0ea2583614883beaaeb482ca6943e3aee6280c4d189dd140e5d6c3be96470ca24e020ddc2650bba17c4ba886032ec60f8c0dd832106720ccc66080872f2655d4b8a9764aaeb5d8c199979d015619e619c8cc10ebe0c841999793271a1274aba86792ee155d63af928f030a4a14a11925b0246186cb1a94932f3519e624e81fd0ef21a5c28e858510ea229c33d86be83770f8cba8976304ca19e404381bb2f425d92a56c397213106ee14a80870ebe06ec6c6c25b29fd2e1e3bc86970a3a2e1a0ddc2bf2f3a1de42ee85f10ebe0adc24e8b0d0d3206ec6c6944528220ff42008647217a3a0484d860929593636bb8851d2ed919e6ba8826507c63304bb182bf2f3a04a409a86738a4e3e0a1f1d7512ec646cc30182650bba02ac3af87771b1a51a4aec83332a964e34b8a8087137a5d944cc83e329124a3caba8185250a508c92d89e10246186ca4984972f310f8e2ee85f10a3a1a5c19988dd11b61d7c31a81f3240254cc2d889e10c12125c2c2960d10ea21c4453883d0d7e4e5c33c86770ce60f8c90e4d8daea25d8c13285f11b1a021cbcb97a1a63206140a391acaf2f5d9404391b30ebe5e5ca22928f030a0fdc01c8115017a0082bccd63513d55e5ebb887770a3a1a5c36388ad102e22ac43c96792f174b9c4cc5679ad9657be15a89929b1b3634ba88cc104ca17c43af95ef2ec61ddc2908697028659e4b3f89bcacf307dcb3d55efa912096caff55758c7a0fbcb3c4d8daea23304bb185dd0ea23634bb297992ea25d8c66085f12aea272c4de86990282149cb3f5575aea20994bb18d8d2eca180c2f887510ebe57bc29094892f1647fc0e792b92d8a0a44ba5977f0d0e55d2bc5d7512ec636342549764abdf5e2c0a086992cfe5da26c6c7770be257bc14a8d8cabdf272c3df89989b1b07e429487590ea25e2c34c97972b6236341c188752efe57bc2c05201817a030c90057158ebe53fc0a5938d040a0984b8a579f823e132aaecd5d913d20ce44c155d986620ccc4c65469a8d257644f45469866651a2382c8830e0a1afabcec2b7151157f6afe91feaf370adc59657998c26191c253845d0b115e5e34c832718050fb602683ecaf2b5e2c4e55793856e2c32523c6e90dd6291abc8c39f24e55e3e1c9839113495e1ebc38a8eaf030adc59e8a912f022c4abc6c87925cd5e2e15a89b8abe70afc15b8a89165a156c1cb95f12be51fee3bb87fb132a27544e481ed2f13156caf896a4ab2f07b40949596836f0ad44cc953913d607b42ad83972be206dabc3cb112d662cfabc2c2b716795e0e3ac875124655e063be959aaeff0ad44e3577d81ba51dabbdd3a108a60622bb4c9bd132626e40f886992ed132564de89930efe04a464a81bf035959fe15a8777133259fc36354d3a9a652f4bb5851d130d5de64c987bf13715dc6bbb9489a91226fabb2d7712ec95dde15b9776aee30afcbb85777857e2c92bb1d763235e4adabbac2b714595dce51b82b7131933066608983056a25f2bb8c2b716515db63bc976d03fa161443a88a70d8e02e434b82bf16915db63bc976d115621e42c2976f83fe598abb6c6c70172273634b89ccaed728d415b898aaed30e446015767aece0afc15b8b290a522caabb3d7630a525d964e182b513cd5d8e8d789e8aec314a42908b32a9a70564a69575f87e60182787ce9701ca3c3ab99d23b039e0c52758ceb12e6642dabaec1ab13495d6e5018a070ab2268abacd0bf1efe0bbc8475757941e0c9c5065755abc2292aba9c2c52d1d5d460429744ae9f0e2c5b4574d82523e0a9f6c55927d95d2e3ac87510d161cc2b9bc77f076d5ca6131825906295c9e0519736ae3f1dec1db570795562d9c1c78b8aae0704d40904a33ae0e5c0cb93851d14a20ad451957038a521484b815707ae0e5ca428f971eae9317941fc5747a1fa193c87d572fa7a25cbcb9b574589565c72ba1d7430ca6193c75b57439d6a1944765574181a21232a9ec12f2a79300e3bd8c02ab8716f4ae1573fa196193c864500f808e0114807573d823e14428b9d1732e77194c328919aae7307fc0f981f9141d5cde30d8282ae6b15445c1573382ba3ed2b98c20923fd5cbe00e82d8ae271674b89572d85c6418282dd0991ef20b9c82d572b8ece1d7cb7a921304d15ca652a82b5146d5c9e52982b514695c96aa59200acd759c4b3551b5a36a255c19c88f295470e141c8839315455c8e094968eae43294c0f68aaaae3f2cd415a8b80ae075c0c599529da53a179420a571d818203fab8dc3912d964f740db571985320df414155e783e6579ab8bc34902964e34b8ad6cd02fd5c4e2cf8646ae2316f4ac05575872655d20d6c1f107225b2c9ee81aca7bf07c41c893df2d955c3e1c8838515415c361c88385150d5c2e15a839107262a4ab7bc7670eb21d943a896f6ae130e041d0570797120ad459e5705adea5aa2b81c2b516fd5c0633192808133026404b81e8adff10542268416adfb003c00880dcadf7130c2a054aba9561612b7cc6990ef2583ab7bd2bb048158d60f99634adeb17742f38268ad3325644a78951121225043b786750ade1a5cb4c56f3825e285ab78c15728460c5ab77c01d0265) (ReplayFast.packedGroup 6 0x5cea17bc7512ea25754af9967f0786073c0e681eb0ef21d6417b897f12f225f43df861305120dfc4c094d3031e0e2ca5547bf8ea20f0c0e781eb077e03b4ba882990c36534c3bc85852d4e21d44c788a72f0619c4b2442f785ee56d44ca86330f7d0bde3a883c303d65914439924710ea1fd43de8529039a1d64ada899502521efc0b497832f2206fc338854729f20bdc1c582c325662722b3fccc129465de42948699028256d4329967eabe75d44aea95f2adaf189415b8a0b2c6218cc51c5367aef20ea49b356d58c265d443af97732be65e14b6f96d72d575aacb6a8a64adaf03a4bc054d38ebe534cb0696d5a5ba191ab06d2b929a557cebb98a0313a65b544d154a3af265e529dccf53053a3d72557c38b071a2aba9c2c391070a265a6f2c35b04d12d3e1cb88bc87c704a4b8d41bb83224f7a0dcc35b2e0906de1c48395132d03b6a518de507c602acba88751169e06dc0dc80ed03760e7c1df927106320d0c9c2976a837706dcbbd81b9036e0f8cba881bb2ed506e60db975107c62d3c6f28495277206240dc53b98ea206dcba883e3169e0e7cb068343077d06deba883e30ea206dc9dc9764836f5d4466083e3169e02ac0db83392be5525e32986512349128e3a88759292e158c31984a30e5e5a6eb6297130d1537966f294a3aea21d449c983e30fce5d926f2c3e301565d443a88b4f1bca528c1cf83bf24e20f0c18c83432ed607acb0693858a4e1ddc15b8a8f270a2c42b06c751073e0f0c0f592712ed60efc18c89d12b7b1ddcb3e5385828204a43ac87512d7e05a433887b90e661fe42a3961705ca4e12a51d75107c65d943a88de52773158c909c4a90b1148060fb81ed13313796ba883e324023794bbd976a9bcb48046f2977b03775d441f18b4f0a4e0f8c06180bd2ea22d3c19c81bb0ea21d7c15b978712562a3c1a191db02520efcb928313052e0e647049684a4035d441f18b4f2eca330409a84a9025a19ec3448fbc9f77157409a868928593796ba883e3169e06dcbbd81b8992b04a4ba941b981565dac4d08a0502520ce42ad81b8836f5d441f18b4f01563304aec8527198206dc64a41b9872e06e25a7d763169e0e7c938978514052d3ebb19773169e5decbc24b4f9346281c50181ed02520f1493883430732274c4ee82c52742151cb47467986422d3a317cb2d071a2c5a1f1c62f093a19e431794a30ea23eec9c983e303761d9c3ac875f0a3a021cbbb96f504d24a14a22814d251e0a44143837f07ee496c90946798ea23eec9c9862f057e5e74a5183e30ef202acba8875f010e5bd410b8de5064219e4bc986b90c9e4e34a43979b02ca312a6f2d4a31f76085c317875127260f8c3af95bd27725e4c6258165271918bea5187511f764e4c1f181bb2ea21d643af862f0a3a021ca449285288a05349478291050e0dfc1fb925b2e5518bea5197510ea23eec9c991b307c61d7c3178de528d20cccaa584972402278410b95329bcb5d443a88fbb27265dbc1f187790b0a21cc923862f0eb21d7ca3483331332021c14882872e2e155cb5281cd06fe275a317c1bb294618bc14a91ca8c5f5d443a88fbb27265dbc1f187790b0a21f440b81bb294646cc3af8de52cf25e544cc954b29fe4e34b4d9201046656ec317812f2d9a5a12a51c7511f764e4c1f183190692528cbc985232b7b1274ade53b983fa4ee4bd254a39f760f8cba894a30a461d449c983492f2a0c643bc86531bca5da415a978aab775dfc4f554a387c65d447dd85230ea24e4cbb783492f2a0c64add4c4b8eb21d4414a8c4a9f771d447dd960d294612747dd94a306320d0cb6b83e30a4607f43bc858510ea229c15b8a2d2c1f1a64b0756d787c61274b1d56d3873e5db2b1dc2b72b6a58ec54254a39f760d0c18c83e30af25d443af94a312fe25e4b698653092e261405e80c30172534c1f7966a81731de405c978d11555b4e7dd975107c6528c291897903e61de42c28875114e5b4aa51c34306325de41d497a303f214a43bc87590c6a194c24b9367073e18ccb6b92730ce2151ca51536783f214a43bc85690f7e266c4ca89a50d3256c4b708875110a1604374854726ce267a3dfc1f90a521de4b4d87bf13a95e8e0fc852906860c643bc80ab0eb2591443a88730f7a491cada89952d36230cacb89d50a8e0e0cbb64fbb87c65d446608fbb067207e4294877901560afcbce97ad2f4918be309862f0b613eee7dd9751198207e41f185290ef206ec05595d9192a0ad44cc969b13d65eac31991ca9f770c641f1975119821de405597a31f760afcbce97adaf5203ac99a57a983f214a43bc87590ea258acbd488c2af270afcbc94fbbaea202ac0dd83e32f460c646608529192a5eac24a82b50c663eeabd5c1f90a521de43ac87512c8a21d4439887d0f7a491c40b96791332230cacb97a98a8e5e9e1c18cbeaf470c6466081f90a525e8c15f97a58ef25e74b4d979aa7735c2c9dc57a3863233040fc85290ef2325415a89992d3627aa1f1d7510ea20f8c9c9976287c75d44bb997a307c602acb6fc7512dbe0e7c1df83432f4a12742bc9780af4b1d441cf83c3039e15e43af8a6525ba4ae432396c52e26184c3459782aedb18cc93956df83f25db2b55d2b914c958f60fc857f2dbe58f21f1d7512f4607e42bc80ab0ea25aac1df8399073e0f8ab55d7510efa268cbd183190686))) (q (ReplayFast.packedGroup 6 0x8143b387650ea247fc0c092212aba007400c848101b93796190813d03ae0e0416195572b820bca452c75101724e4c03b97512ec6528c19080ed050a1fce78b944921311c5e0eb81df015247620dcd3632e160e5cbce4077aea21d4405c939300ee0dbc10280ed094606e4bb187770c6a56ec1d086eb05324e6c0a6814b2ee251a4a1e94a280ef5d443a880b927260dbc10291b301da1d9c3ac87650f8a1c5c1ce87310532085410b827b2e964764331807706fa098c0ec955d03011f16102875f0692052c9c682cb042a5ca409c817e8e2f5d443a880b927265d8cadd867705ee1f143bb946929461a64097855b05f61fd43f988b9114a579438b436faea202e43a893932ec637941b79765057e5e74991952ea44754bc1c69222a7371d9c3b2861b05065c9c04f81e8a6cf555c0df836aa4471bac601436f8ea202e49c99751236603b41b7839d0532085410b827b24465d2c03bc7590ea21cc43b387650cc60df40e681d9032a5574010807725a1488e07697510ea202e49c991b306de0e7414c827b042a476430d82170eb2095c131922306fa07640ca802100c21794baf8646a4471d443ac81650e610dbeba8875101724e4c6f291b301da1d7c911936729fe052c9c682cd2a9608cc165939b05320dbc10a82172e520084a99923f01520744b33539b859a0854b9753678ebe02e43a893932ea25d8cbb282bf03fa1d64a5183212f4a1474bbb8087260e4a3ca0892852456191c30d8380a4471d7c05c875127265d44bb197651bca0afc0fe91b30eb20c641a497a50a3a5ddca229307251e50441fb922b0c8e186c10a922307014d8e15f979a9bcb5d443a880b927265d946f297510ea202e49c981b92ec60bdc991c18f071657aa6f2d7510ea202e49c997651bca56ec97ed7630cee5d943bc976f05ee15641cb95071f775d8c29197649bcb5d443a880b927265d8c3bc91b301da1d643af839d0e621cd414c86710a8e0854291976f0b0221d44538de51f764e34aa593d09f775d8ca348c8e9bcb0c641a48c8f8d861a64a514c038cea148c2aa9440951b4c8c95348bd8a2a25423fdcf0101ca3a023e2d78f0f870e5c4f547bba4b637820e2c04d045105be11986310b6102e6ba887590ea21d7c05c816f06860efc91d83c507060e641cf81eb039a073c18982c324b607143dd97732f425daa3ddc7bb28ba0adc5478a93067214a4b2d85470a96150454647bb8f760adc19c81290f862cfc58e8677191e52523e1c3390eee14a424e962a8f775e1415b877d093a2c7c3e18b40838b55d40e2977312f226044c7976b0cee1bac2ac9440838b07144d189a513420ce4b2d85470a9615044cf41c5838a1ddc19c81290f76151c2a087c5140a22f44ff47c5ad6a153450047bbad3a2814b4789da838b2774503975b2e4505beba88cc12ec6071407687bb06720afc15b979d02521f1409a85270cf618ccaca856302de15446018b2682df1ddc76f8fd301ca193c0b747c582525d8c3bb83392eca5d9c24e93c901ca5ea23ddd751038a3304bb181f5057e0adcbcd979d072e04a43dc88bd2eca3eec59343058ab64d8a0e2d75101720c14aec8cc124025d8c12182f7038a1fec3dd959f0f8a038c4f286332b2a300ea98969a8ff75d4405c83050486071466095d92ec61ddcb5d96788f775d8c3bb92fd2ec9071617b8cc12bb20e441c589d729220bdc1c8812924025d8c3bb86352eca5d9c99a855725ce4cdc33d967b10ea21cc0e281bf29122154453924727c613e436280250962194cb128de12aa60fbc4f04305aea23304bb195bb2bb219dc900877705ee04a41cb855b2be206c40df852702d2592cb6187ba85ef57bc4cc41b9a37a275a0dbc1b713320e3c4eb40b9aea202e41c181b907320e7c17b83050ff65dd43bb82b72f32282c5178a392ed60b1437594952742200c2a3965e8ff7300c0fa82b7150a2c2c58a83392f111ee619c96e2860b5dccb8a82b702820c7c58f8a9116820b1409494952d5e201c3a4964e85ef18d4aea82f7060a25fc4bc8981131e1ddc1d38699058a1baca4a8807100a1ff445f81c72aad0c1617b852705ee57543fd42f7aee6274c4d189dd140e07b409482c52d2106e605c83832ea25d8c66094a3060a37941ce82f70a521484bb297770ac606e217bc1f502820cb417b979d025205a43dc87f92c2e0b14a974de586b65d44660976329460cb4bcb4305aea20c1466041b98ea21d7c2c4858d039e144c20083f7080606e23dfd6e7274d02e6ba880b924e25d8c66094a306b61efc293927119820cb409a82bf2e9a5e72601c1f52d111efeba89271060b4804bb1968929450bde34c832d180617c40a0832d27360c14031821d1bc902e63a880b906320efc8e940b985ee02e4ba887bf2ed607d43bb82b72cfa2c423dfc2f701725d443df849d2dae07f415b8cc1145a282c34c852326cd52ae96e85b0a6cf1de42c296a710ea28e445396732f051efe05c82f701da1d443df83bf04c658ec07480eb026a04b471847bf85ee02e4ba894a3093a56d217bc0b901da5d443a8875f2ec65dccbc283bf07860c640e796df2daa03a414c861b2d565e0205cd7512baa57cc05c976b134227440f695bc817357ccba895d50ea21d7cb3f83bf078609940e782f70f7e25fc4bc8653092e02e4b0689848f7f575431a84970f7e18cc9b347bf8a52) (q (ReplayFast.packedGroup 6 0x13a470640038ade15ac001405980b20fe2422c49f108e5eb442284472f5521162db856d0ad25e5435b84e9183e3594bc988371066218c422852b2f3613b4269815917a631bc6b78033298d5eb622e97abaf5613a42728d76af5735ccbd4c4ef1c015e566b98c39106236c224fc49f2f52116c2218c391b625e4c4198827108a5e6c5f383ff2f295e6e2b785692f355ea6706849f908e15bc2b497a909ca386422c844118923704bc98833104e2114652849f1b46039c1ff8bf8af53116c22b8443108e15bc2b484e5187a36d4bc98833104e2114652849f1b32039c1ff8beaaf4b075c28857a38f121622bd0cc8709da3802bcfc4e509e6320abcdc0e7093d5e664138ca4906300b4bc9883107b55e5e2b7856b0ada15a45d083ef172d5e566528d94af170f74bc597950b8e35f2bcad78b0c9a17346c1578baf16211c274864d0b9a3832001c8290f2620d440d842100060f6abc9c56f0ad65e4abc5c8470b8e13a4703409d813a0082424c56f0ad6183420f4847908e194c7134847af2a2ffc2b78569109220a442380eb093d2126bca8bff109236242b7856d2f1532962b7856d19495e564248d890ca6102c713579381261082bc5c3fd2f155e3608a8020a9570f441ee94aaaf17369cbc4c04707cd33b632d84ba9093212462782950ca238b2424c0e9005a15bc2b4849f109221143da881d24ca38b414494db19d95e1e3c383beaf0b0d9414e826c884b18342125781804a01babbfc2650309599e1fe9666a59b1e2496657798efa160abbbd35b0b3a4de23e9c2110fa54d5e0ff9356aeeb1a043419532aee70ebc353876aaedf08142c5576d8d5a144abb5c66705a9516e0c7945b274d5da633f867b12ed5d9e8f980d7047d199633486650ed55d7e354876b0cd21452badc6d527d55d5e2f1823ea3ab1dbc37593a723aa1c4aba9c65f0cba1daaba8c5d10d1934ae374854f0e1d0da618d82c5103251b41b44d299a5634a40f4574d8d461a842d8574b8512501a860d0c1219a137484f573b869a4deab9cc3ef25725cbe0ef8490a413536490494b2ab0f1a9cac3572b8f16563ab93c5f92e4d5c863be9720ae4f17fc920572387de51bab90c1fd093a1612b8dc6812a555c5e352851280eb130c2a2407380ea000403946178c2e10dab8ac5e90ed55bc633d96f0ae17098c94157078642528ab82d705057e0ad44d35705959a0adc4d656f58f121632b78c67f16115b9e57a82bf13695b8e33f854f22255b860a5817eadbf198426256d78952162ab6ac6330e6d5b0e12b8360ad77052c1b04cb999721332b55c2052d3b1e248ff569b86a61a2ab48c5c10b4a185492f8606ad1329d415a8a7aacfb094c1248fe8ab830f4cb3e4b7196e25c1a029c2a100a52aa62ab8549155156f6ae095bcad0f09141298ffeacff09dc153564d8b7a553a8d3c549234d48060fa9200ac2f0cb4b0b53978b9a593231dc63b272d12be3c484aeabff1ac4aff55c78bda571a335c1510cd54736a2e91cca53b517494e567d8bca16c2b3cc7790b0159ce12282532049599e2209740acbf5bc4905565b8bba191ab29c8b5261613ac2688fc6ac9300ccb43405380a6572ab22c4e11e3558ee2f3823aab830aecae047d38c221f4c3f755bdab7a2bcab15ca23056a2872b12c51b15fd55de3be95770b0558362e3969288fb179423e8646abe707fcaf9560995e607c453f55f383e629eaaf8c4d509ce46327e0c4ed09ca134c7e055eb853a55ca7c0cf7b1f1613747c055e588b21cbaae5c5e70479142e2858544aae7093cab94ebf9d7e13d426f90c49d7f429c270909c9c9f3afc7258e4f09ba396275fd5cb09ea137c75f55cb9d56138475155c185662ca2adec2b515a156e6241923eab3f47640c3559589a213a475f525990de00a492c5575aaea44ec8a384d3226555d6aba84d109d2464aabad19f09ba461a808c047008a4042aabc66d2f3d54ee3af96710a1a12f495055078c36191a50bca172a0d54be09594eca8f30cb4b5f53c9a8f24f22a69d5cb0a4e534aa83d7392e4151e619f975682df51e40b7833f147954067e084dd1f4953e60c8854d29f1534e2918a52a92304aca9d40fd839e077c07e54898d2e140aa2ec3d307a21052a24c3d307a2104250bd73903ee07c450b4b7196e20e241ca8a9e96e32dc41c38ac4a87b0304231541d8dd6063ca0854198dd206442a98534a823594c38a53c995320c9450c52fd818257da935c1150cdd488e9d8926b274d05bea3c8b5c81db03b41c48395154103b6563838716e501de3a880b90fce01dc3a880b9272603b4ba8875f02de4f241a4938d25fa18ccbb281fd2ec64d8c33b8087282222941999222a82317246b553d18bca58220b7d7510ea202e49c991b300ee184c3af93c9069253fc9c682cd02dd4f2605c97510ea24e4cbb294a32ec64bf403b8633064207f4adc9362a5fb5d443a880b9272601dc97e86332b7548be1c5922f283a038a6f2c7f52a6d229674680e51e151fce3bc95008f8b19dc251c7790a3a55f4a0c4481836e27aa1b7c08704d101de05c836f09465d443a880b927265d8c03b93630cee0dbc10280ed037212041d082992736052ca5183210d121fca240c75101724e4c03b81b92ea25d8c9b1867706de03b43ac87c529460c8434488a5042a37942408f0b21ae039474682671e2f193c86a448184c6) (ReplayFast.packedGroup 6 0xcc45d98c610d9a1daa599c11913ef1254a9889f687c70cc41f14b038ce2211e1cb84bc8a170e5425e41198a1604640ef80fd0ad615a424a884712da0fbcbe185cf0b86103a423c11903a212548ff450b8a16125421393f08a1704640ef875f0912144a25ec55b282e0c1208cc0fd092a046425e850b0cc219f61f78b388a171d7c1f79618897b12549fb421f87aa5f0208cc49529d61d6424a811903ae109c285848c82331d7c95c40fd892a046407e961d043e03f408c978b092a1d3c3a696710cfa162c0e681cf0a86150496e84bd268d19f608c855d01f9127e3a8874f2e71087e07e81190ade15b410f849f0f1254c45c9449f892a03f4b0e8118843f03f408c88470ade15b424a821f0cea127c2c491ff0abe0744a758b94893f211c33a80fd023215bc2b687852f65087e07e8119092a1d44b0e40fd8232127c423856d0ad2125407e821f0cfa2c0c1f78b330cf62e9a599c3ef0ada15a468e848f166618141598afe9607125407e88470232087c68e856d0ad2122c246875f03be4ae4bdc97ba843f127c4238b03043e102c9f94b03908e046407e8427093e12543048b0307fa122c24680d501b203f41e881192f1654cc26183df00412c0e70384ed1919182608a8435807e04e210fc847023203f4213849f0ada15a424a942708b2087c30484d31bea10d45f0460981fa127c2b68569092a381c5f3843587fa599c0738b3913f1087e61984d3187103f608c978b108e15bc2b68569092a2e4410f8b03086a3854304955b25ba03f40eb84590a8518265818e1507fa15bc2b4978b093e04642b68b9112be087c21a88470ad65ec4a9d84bd0b621824b7b8d9517ce5e6c6d856f78232211c10f84e52e625bdc5f557318ade15a4bc5849f023215b45c8895f160610d442384e52f6254ec25e85b10c1238541fe856b2e6236d46cc979b808e0f9c4148835083d5cc608c88472def15a42b785612f3538562b7849f043e2c0c21a88471c0e2fc46dd84e51c2a116422b8c431c46039c0129208aa7715140eb850f07fa4fce70384d31be934860cb8020886b2c0c10f856f0ad2257c2b68b910232127cbc58847092a3484703841709a60fdc1fa84351be93486bc58b03088a087c2b7856912be15b45c88119092a348425e80fd268f10b42d840fd8ada15a42b78b9125ba4c1c2fc85fd01fa29745ce8afb13e2149c0348be69a435e2c08c8b0307fa15bc2b4895f0ada2e44286842d2f2910d625f84bd0a6e16c421a8021007e5e7cbd04b038232211c5818d1d9a3a13a427284d31aee14dc6b74d1d9ae613742778ded0a6e3802581c56f0ad2211cbcd856d0ad215bc5c881191606257c10f8495082210642f0978b097a5cbc2d84c1395f618145ce4b038ade15a4423978b0232087c24a8419082217842b68b9112be5ec429e854503ae14443528b9d0cea5ebc5cf421f908e5e2c24f81192dee15bc2b4895f0ada2e442b3867d080a556c10f850f0a1a5edc0eb81cf03c20544bca8545086a4fca33ecb031c0d087e2b685690ade2e4408c88472f16127cb7b8567092a511c2078b512ab65cc403e807f006600c452e8afb268e5e7c98483292f42087c29b8b2f2f5e0ec4a9d8b9f0cea19f45ce925f1a4234744188c12ae63211cbc581190ade15a424f96f7092a103caad856d1722511c5a884bd12be5cc40eb814d23ba2974be297ad0a8610d42d885f9173a5f1e19691a8aab715bc2b4895f0de65ec45cf85f92ab55f162b685690ade2e44b98814d108e127c08c96f7092a103ca2384bf0a6e5ebc5cf86750cfa2e742fc860523f615bc2b48a5d108e15b455a813302564c246378c7518e6000c91257af8ac20462b98c8472f16127c08c96f7092a103c2b685690ade2e444af85132e2e5e545ce8675173e5cbe21685610c56117ab7bc56f0ad215b45c883ff081600dc70384e509da134c70a8c8d1bea1584a638b9f029a5c5caadc675173953ae21391f0908b07642428544823315bc2b5856d0ad2125408c884517422e5cbcb8b398a1e14340ef875f092121162b5856d092a53ac422955b17492116a758119093e211c24a8b392d7a0fbc42256bdad3a1a94b5e53dda7ba0edaa75c49516b546a629394ea823315ac2b68495023246a4b7b8b5b17495bde24a81190ada15ac8d4955b908e27dc3c48675174527de0c4856d0ad62df4b9882bf13ed46a624a8119093e211c2b7856b16720fbc8d4867f173546a624a811916b71e142b18588967306242b7856b1672073c0e882050a265c5c3af849116ee2e6452d8ab30256149cbd74b39ad3a47fc3a787510f0a144cb978844960713a46be4119892a5e2c42385690ad615bc5cb979728de2ce42b68ba1288e2d6c1eb955b2f86077c08c91dd02aa124426583df2dee10448d480331606087c98457c3aeda4ae43af86a909165f0621485b0af6f5edc6b784f518f95ede26e97b6af7f122c246875f2f7b077c28a57b9892a5ee2bddc67f17515ee62b0940caf6f1384637540d891612343ac940ca84f14f429f8759284d4e560ce9394af6b158429e57b3aa622e52422c56f0ad62112bd8c6f70df616c2130c26102055ebe19f94eaaf5b13d4bd5c4f31aed53ae3a481bd038e1cfca7552058e9206f40e3873f24095e6e33f8b9eaddf0044b7757958bbe1aa42d84845973219d45cd449f8c9a211c24f88451b06))))) (q (q (q (ReplayFast.packedGroup 6 0xdc0b681c78aba162a0b6c0fd035a170c24a81190ade00dc20c806303122a942b68ab10ce21d240de81c70e7e07341028a11064a482cb5e93c9156e149c0b643258ada00dc08c856f156212fc2ae80fd035a170c24a8037081e106402a85c90b4616243a68543013a11a2157c495006e08040c4811901fa19c43a1856f038606f439f856d16ea2e542858a58835b125401b82010312046407e87430ade070c0de873f0ada06b41578b7515622e54338850b14b25aac34442af81fa1974330865f006e14440eb96c0835b125401b81ad04031e142af8588835b125407e80370d0a1e24b0e408b8a821d342c44037823203f42b7856d0ad22e443c681ad011629740a680370a22197435293ea806f15b42b4856f02322e4407e878d006e0fd40d683fd12be15ac5cb84950cc216c4100972f0d0908062b685690ade04645c880fd0f1a00dc1fa81ad080a022c52e856b172e257cbd885670daa1814922924315f62de40e992070c7e0abc597408b8ade15a455a81590256022c36a860515f604d419a8c60835b15b42b4856f02322e4419286a5156a03f43388743038606f439f81ad0cc25c6c9478b9f108e29720d6c56f0ad204642b68b91064a1a9401b83f5156a1e344af856b172e03f433887430ace070c0de873f0b6206b452e812b026a2ecc6468201173e498c309864d1925080625e8383071e2db413e9504835b15bc2b481190ada2e4419286a50ad62e5c24a928f097e06b41008435083108060198138835b00dc0d683ff0ad215bc08c856d172200dc1fa878d12be16c42b58b9701fa1254b97868c835b15b42b4856f02322e440a68ab5030206141018201025e2de40d689f0864b15b42b4856f02322e443c680fd1572075c5aa868a811715bc2b48b9d0ada2e443388749037a071c39f808b06320c945a8816524292d563308b398cba144255cc56f0ad204643c6856b172e257c2b68b91006e0fd4bd880fd15721504599c5610d112ae62b7856902321e342b58b9712be15b45c8803707ea5ec407e86610b6251c407e878d0cc21a142b4856f023215ac2b08b9693ef1584a18419b8336348204ec031013900de2b481190ade15b45c880fd006e198432e850c806f15a408c856f0f1a15b45c880fd092a27dc01b814d2e2e1a2a01bc56f0ad215b45c8944716a22ad43388749037a071c39f8a5d006e0c945ce808b8256149cb2540378ad215bc2b68b91288e2d4452e8325156a15ac5cb86a52e2e0544095932518e6318436a8417191a00dc652966b1052022c2178835084231d2192c319065a0c9455c8b9d16f22c0e352878b0dc127de2b481190ade2ad43c6856d17221254207841113ee2c0c0a680872e2e181a581c78d023215bc2b58569172e257c55a8495081e27dcbd8841100c615b45c8944716a217c407e8a5d15722c0c3528b9d0a4e4812581c56f0ad229742f88ab50ada2e442b38513039e077c0f0812b23522e7436a92072c92318255cc32d0652304a4fbc56f0ad215b45c8944716a217c498385f914ba2e7409597c6908b353c69d84f118d11e362e880fc8233125408c849f157227dc3c681190ea21d3407e86710e86070c0de873f0ada15a424a8b032852109c39091f1108a2aec3428ba903a2077ca71878b0da6060c5bf850b14c52c0e55c89f7023203f43a181c3037a15b42b484950b9e172433894290e422ccc5d44ab9aa6227da530c207077927de08c856b0ada15a424a89f7093e2e824fbc65101fa27dc2e485c3167127de08c878513ee1ad43c6868501f927de08c89f70ad615b42b48ba10f122e8a4fbc119092a127a3c6c11916de1e343c28789160603f4331874f0ce21d0c2b581bd0e7e15b424a89f7174a2df45d18a612ede151c55c8b5706320c9c9c68b54957315ac2b6839515712d5e38993a52e3d29862b6856b17462df45d280fd0ce21d2439f8a6116ae2e9c2f886c1115a205ca394ba78a4e194c70349f7823203f433087510e9e12544fb4b6f960603f433081190ea21d3c2b5856d0ad212545d089f787de27da581c0fd0cc204643a8874d092a109c422c48b108a47c24fbd7bd0921046608c89f716052d5e2b5856d16fa0cfc5304b398ca6388a599c547084e118c55d80ab16660e0c1c78b6f033a4e542648d1c9667507c9484b0396061ad407e86890ad615a42b68119174203f424a85610ad615a42b68ba10de6109cb0a8661284d2c0e08c80fd0ce21d0c2b58567038606f439f856d0ad22ccc5d089672a7e2aec0978b03070659545d486f32eea1a04341872b16ae5854a71843317662ce25abc6f32eea1a04341872b027658540ed84331673489c3b541ad83861cfc18c817d035a039c5dd4b03966615b408c8569157604bc5818a632a7e15ac5d080fd0ace2ce45da8c6929c62d5c9888ba7022608040bb91ad13f22f340738c1896af15ac2b4856d17422d5c8e48cf7058a2dbc70ac19d1a3b1bfc1be4ba78d4e4c440a586631c1206749ca922d090e07a21e0c35307812ce61cb839117522dfc34086832d360f0610183c096070464599953f0ad215b407e8abb0ada15a45818b7f075604ac0ac86710e86070c0de873f026a2ce44238ba8967315b42b489670ad62e842b386f32eea5dcc3b58b570d9a0c7c6304b03825605642b6856912ce15ac5d087430ace070c0de873f16062ea43799775026a) (q (ReplayFast.packedGroup 6 0x2f4652f869d11fa29ba3c0c69d14de1e0452a88fd14bf0afc4c648fd819e4bf23c0c69d24e229ba34ec5790d3a29cc3c08bd08d3b191452f849714321a744c682bf14aa4f64baa469d9432191452f84970d3a28a464497548d3b191452f84971432334cabc93b110fa205c439889b248e21c40f9877d0ade18d414d88fd045628fc34d8a4b27b231b452a469b90061564375818f274e0e3ca5794a92496523c34d869d243d334e13582752446292a5e8ca6f1432191452f84970efa07cc2c1887110fa200c40b8cd3131a0afc15e8a5514524f64435839f149628fc162838b0c662f42669c75f2a6a295415d83912e6e474c51483190456501c188826b04ea0b0c5258cb7831e0d9a3c0c55714310da6537821d045628fc16283852a821e048e88369076e1d0440987fd060129ae6448a6b145132269ec82bb14a929ae13a862511fe085c5358a730dea0e74a4993ab03b21cc494494a694d723fc6448547196e29ac2a98a18996f085410b8275033a1bfca4c8381023e19b498a94a699134f6452a839304ea194415f898d0182033cabc95f7045629bc8e9935698db0ecc8e994b098c300ccbc64c3f874e05043e74c1d85762dfc28d8a529833074c0f0818090a7160427d885310e50dae3a0836a982712649d84bed8dea49ca5e8c18f24d24d6443880ab10060a641358366979b0e7cbc34bb58b3a169c3464bb3871a1d225d4c7590eca1d44aac9238974f0d1c5d2c6a70dc12e8e75f8f808c0317ec30085b0973b118430b8468973716f42dc85bf23492e6626884e91e712e562dc85bf2339299e28c852714cd2e3e2d2859f0c0d2df62d485a30c0d2dd690591d696ab1a9c1894ab1810e061252dce2b044d088600383ad075e0ec41108cd314b62ac460e8bef19f62dd45aa8bd1048e0a4469c836516162b2c17f82651a352dd65ba8d810c9e35ea5aacb5515622fbc67d8c1d0442296c66983ad07620a441338d3906ca2b2a5aac00704922e3a558c007173608846698b751b02296cab087e10fae001ca798d5d16ea36043278d7b080a08846698b751b02296cab087e50f6653ec0558bd1196e32ca110c287183a08840728bd1050a34e45ca8cfb17322e8a110c221050a34e2110cb9d0442001c1d783b1172a33ec5d18ab11592551c5aa4ab1850e30745ca8cfb174653ec55880b3173232da558cb9d04421eb43d791e30fd62df455882c097470b8c6364b9d800e2e6e123824917a22e3e9a88d7a84430adc11048998056069405b422187620eb4a6b8d6316ea36041438c1d0c1a0a1469c8b9519f6088465b8b8f29b2361c3da889910a108861428d3904422e665cc82e51b0d2e6699d826305ba346a110cd3907620eb4a6b8d63050e3074a7d83cd000e083c1d783ab18da00ac08481a529b21eb43c88221056a2a5a5c7c3b1075a535c6b18b751b020a1c60e94fb079a001c1078bd1196e0114a6c87ad104a1e44212810d021214b46b694c118d92dd65ba8289052a334c52d8b8f19f62e5665d8bdd1b0e0bbc6364b8f983a001c1d683af07620d94bc28b0b0fc20bfc3eb8d1b16fa551c63681a5150d2df6003826304ca2f44a948d7a96eb0a4c69c4b6f85fe28b25aac2ff1a352ac61da8d1a94b7001c14e8cd293db00ccaae457b8af63f3489d84df230d15ee7e284eb09aa44ca1afc57b099a194c1af457b9c0615ec6bc89ed09d632224f6c57b1af2542c2688df28af70d7c2bd84430ca2386a2bdcdb70af6386c328835e8af7116c1fe8d9b06be11b424a81e70ae215d40ea8577187e04042058bed1c06039c4f6435f9bb20d7c25b857b1af2296c26f8ab11c3d2ae610880910f210d7e2bd8d7906be386c55c8db7052a30fc0498b550b7e387ca868df309a2380a5aac295187e4d445f6802928050d7e55c857b1af24d445f680290b8e18942de886f10461eac5aa8c8906be086c01d846686bf0d7c121826500e205746964b558b7a4d445f6802906be171c3b281e703c61d4c0ea876124ba090c12d82652b0201c415683151a5a48ec06f8b2f863e528a55cc57b1af24d445f680292a2e10fc21e8ce3187e386c55bc0910b7a500a558d50d1be515ee2bd8407099915ee226857a94b713d426e8c892a1637ca52cd40110dd27b64f8851713d90d7e2ba8577008a011c1af4a118ee658ca4f7c9ef1eee13747b649ef89ea137c8404847ab4209c23c6c59923da09c23a4c321058a1bac33b96e50ff2200c9b34567858a52540978de5100d142e2ac81f3288108062a880e3270622820e3c39b256506b60e7923a82db1a9428641198e7a1cec25985070a6a03f6433885881170ec4321876a806f00dc07e849502da04642ae82010b9e162c2c481cd0f12314c045411981fa05b42e7803702321d0c2b7856b038606f439f856d092a2e3c0d6818916ee19c42b18b9b1566071c28591ff2d3a296c3a78685055f1984947416d892a00dc0c4811901fa19c43a1856f0ad6070c0de873f0ada05b45c78b77035a151c1578b9b038e5a745cc8ab3072a142cb2a8b5714b6048c18c8325829a4b5a157c563006d071e1028a5b0a162aca0d6c56f023215ac24a803703122ddc2c58209057e27ba0b6c495006e03f40d685a30b92170c0b681c7039a073c10283250b12022c3a7874d0a860abc25f851308d210641fb809c864b157401b41c7892a071c01b416d892a) (ReplayFast.packedGroup 6 0x527a6ecc4cd002245cc7018463014e0294ab38e05224e376c6ec84eb241e3ee2702c65101d2450c6b690569bb3449c2758dd89c073d1c3288f2c9bff100c1ff805507a600d4a4e80209be70e7c9d64dd9826e3ee2597cb2f198137461fc85a5086d32a608a8033195135ee20283ff006a090c9ad85d11af637446ec900720124c24269967d02f6531c8024dd9848a0924851913909a613b48988dff1f4d37462e887dd049240326bdcdd91af640b4814825309a213ac7fa90211bfe3d626bdc245049235ec6e8919d02f6134409b81152321376627484dd1be6091412492191bb246146ffc17b298d37ce9849025203e094c08a8ca91fdd37ae7d38de589da45126ecc4e909ea3f2a6e8cfd909d646726dbc3d305524d241538d1d0ebe5d242609314966b2cd459e851f146d36be9ca85649a3b16ac68e4d9b83a20ab26c3c20523fd36067f7829d206513061e983f502a213026bdd0c909d24352260c511098216c26bcc9ad064e26a26b6c02d012202cc3d687b523da208c138859507b5358eae391d72692485498b4d5da4b648526a7c14d1a931a942884d3b83e615342c14d39829647ea696c6b12c6d348629b95569a3b09e4462424d8bb2093268dc16329d134268f9937896eb2dd498b4bf397e653a267dc23f2556015c8f94cf78b9e1a32671d11309ea437a670c20502960d24a644cbf8d4e5cea65dc5190d8d32060a094ef2c2d30de1a7949a8367063c1c781b287831e2c1e047bb8f76485223cc467014a11e25f2c1f30a9a5de49f0853497c7167c2d5868c8e5b1cb44db82bf15ed22068ca864f232d1cb615d82bd13d509be4408d49052230dc3968e0b050a3384003829d2ac21f943d9826f1956193c0128e0526a22f92396c88105263522137c8811a920eb41d583a104de18cc705426f8e5a22046a48dff04de08840f081d305224a0c1428c3719c2069c5f18c810b6a381409a840b04ca061a44bc29d2ac11cb61d583ad110235241d0872d1c16225c3288dd0912f09bc22582209103225c4408c8105c632ec6844c89834a292e5518aaf1535225e4408ce3190122061d683af2896342444082e51c212206137822125060e0c0f0875d0eaa074c4408135010e061c1aa8cbf0d1122061378221250607840f281d303b60eac22b84590896382c61b88810b6a38149a882650c0a2f949268d29030e0394aec488184de088422b8e0b088236bc30683cd0896374422c8c372506090c440870323ee36e409a88970936056404387a900e62f92440c26f04424a0c1218007041e5d4434486570d6a181470285d9110109be5258c8104de382c1498d491912342465d8ce385de3842644c26f1c160a4c5258c8105c63522525c26f1c160a246708007075a0ec41d5829317ba35246848365053a5c3458b47818cc21a32137c3ad075e1e04708826f19363422137c7811c22001c0f081e503a6076c5258ce1191209bc3f087d70ba200ec1488d4905ba086c694826504c638145f28369853a54a2137cc89149633841b4860f000e0d9414e826e99a714dca604c89986e292c67085bd0c4a0a645f1c007075a0eac3dbc3a10e063024449829d0f6d292e525802d050e30da525ca4b1a921e0470885bd03c207940e981db17c60a1c61b933b19120b746944c898486001c1318be518db0114072958097c7292c6a483b1075a535c6d78c81050e16f461b8093034a2f8a525c3b1075a535c3c08e110c4a0f641458a4b0e56119a52fc72b2ea1292e1d683ab07411e0626e84f51bd6320434ec11524410da61488d4886030e7c1e1426184c218cc3c042618f021a74130830106d2263415f82bd14aa28a49ec886b179a0e7c50c8a4b147e0b541e1838b058a41b40e8864f055a097c835436984c21e0447f80cf06d24f3452a82bb1452085ca5343698f0254d434e80cf055a1e046448a29045628fc1c191f304d629543bf93891496474c50c82c52d96063c1b3d46d06cd0c063c0869d060109863c0869d04c20c063c3878514aa0afc15d898d1452033c9c482ad23e6292c135836884c31e04377869d076209844c682bf14aa0e7c1e18a5f0e6109861d8869d0f021bbc06782ad23e609ac25582610e6232245148c6d0ed60c0452a93890516292c080820906d131b60ea946a84c308742d0975318da075413092e886030e0c34e80cf23e609ac15687812b1e0e6c50c8a4b031e0c02644c2bb073e2952636ccb92ea529ae2ba93be86030c6410e8691061628fc162836729160c0252fc1d52ea51e065358a5514be29ac52a87810d3a033c15691f304d60aec514938906d2292a5e8d3a7031e488c40484950f8e0404055948e94d71e04535898d17a229cc537869d019e47cc13582072712292c1c68a190ab24ec49d3818f092a202408087c7015653825e8ca1910e2200c34e8a6b131a033c8f9826b14e64e9c9ec8a4a94d729cc3c08a6f0ee607f49ec8a4b0dd629ac43888731006491c44d8a190ab20e3c0c7949503620b9c3894a6b94e61e04537855524d11e063c088fd131a29cc5358a4b057e0af452a8a2910d6286451f82c503de31b23c0c8fd131a29cc3b882bf057a29545149271073221ac1c18a4b143228fc1629495100622cc2ad94a88d3b1a7453788fd131a28640f78bd114aa1e0415e8399073e28a45258a7310d628fc1628c6da92a20243e3855b2d49))) (q (ReplayFast.packedGroup 6 0x3afe30986150ed5387e1cb87b8943b287415b897a9b37366c1e14e1187ea1ac4b2f4053984e014a644c67f0a4a3222701c38d26e91c0638082bd0576260a6dbc5c90f0135ee318862d0b612e762b28b9c9a731d3c91d4c898aaa284260ec7830dc11efe3b985590f7d14de29b8436974f04a40b54b6f8b1616245b5c1d10ea247ca59ac56102751f762928c1c8e0325ec15f8a228bd305446a443098dc21e0c346411d8ebe1d4437041018d021a0c2d840cd819a194cad640cda24e19448a140b9ab1a466a04dc49d2bc102263c58ba680a70224042808300a6100c20290bb01361b7c08e80cd01720cd41988af4819b0214041803508060f4c53082072b1e0a443a7810124de0334ae393991af62b7418f8a288173295415d8a288137022404294b88113014c01a8403080a01541e98089010e096404d80b922e642ec18491d30dbe17442f4831f02c2528c7dc8db71a3a043c08a82852e9a352456786e1076a1e245a4851f169517a601a840500a6100c85d80b90112021c02a8259013645cc18491d30dbe17441e98cc11b6e347414282752e9a2b3c37083b50f06142652b838d14850c2685d801d07a657fc7089399022617a47dc83f902c250dc66040b9811209640298055080a100c01a808701360f4c05c86df25261e2c2e883bf0dc20a143af85e90d4a5d341fc84290c4502e685d8bcd01720ef41df81cf03a21d3c3a88315055a1424344811c81732f3410b90bb22e606241d58291050a36dc05c83090e9e1d84380811d2ea61a1a380c5092bfe2cd415b94bc8a13575415b8508861342ec00e83d32732575415b83090a1328dc23cc31f16250c2615b90bb22e6047435e86871ad6380c2d580e90982406483d976116dd022602980350806101402a808926b616742e886df0612526c101828524761d4423c8d7b05520474802447987a6571c69c8d632826044c0c14309880a014c9ad85d10dbe100c052811da2e642ec35e94830d7619448bf40a5adce0af415d89e88133475c156405384c602649288055006a014c044935b02f6376c2018405014903c69f780f11f1a13a47ce40f189d613b487240a5a2e63ee428484eb09da1f7204cc09905220a1c02a803504c6014c04480f11bb636dc154859d0ea24c7c70f409980aa00d41318053011205f40bd80f11bb6100c1ff840507a6026413c827704ea00840528463286e0f4c02a8035004205d40bd826308060ffc21b84690a6e4d6c2ce85a1023a0764929812124160b5208ec2ad23ea1d7c9479748814b0ec42f6829f24c251dcb2991728133015401a826300a602240ba817b01e2100c1ff934905324d6c2ce85a107f202640c4834527b20e7c8eb82d501360a9c0ec8ebf0241026602a80f12692098c9ad859d07f249842cf803500a602240ba817d1bb6100c1ff809905521d4470f4099a6920f4c5ba84630132008425f843681330ec406980a503d1014e0788ddb04c6100c202808308f2475c1858c8900a64d743a886d906c1014e01a80f100aa11e4131805307a6504c92884030bda0c2404c9565050a22a48eb8c890616020c6ed84052e0604541b0952b0e0103d61cb8b6a813301542f69261019e0ec401a83d301ea02640f48021023a2dd41439348991349bc1489267050e1d449ae4acfa3725d1a380cfb90a12380c64491b921f51426329864f23020b9c83e447981e2033c0418ddb04c61014abc82ad050a1d7c3a886d924ce0d82078c26326b6098cae3809b003a35ec6ed8035080610141ff805507a616742d0926101e20224b8291d902f605f4a8183451e463db456783c305220e641cf84790e0245cc2849652959f5c141d5801d0e9e1d343c383bb06f62b3c1f7977d0a212b3eb82818922e64014567851d15ce2c1c5d98ada959f2b3c15b89b0a00b2b4c7e2c2b713693db608d82d507320f0c3a6837e81e3098cae38d7b1bb60c642028063010603c4b15835706c212bc35396892b7a1b643b6933481e3081c1d5808300aa167493082632b8e026c00e8ddb006a100c1ff840507a63c8c7b6874f0f160eec9f2835d05320c5c07896069edb54d4103859d07860a441cc8f6d08f20fe47c0c6a50d620d727b6cf6d0202081c1d082988e030224b829503068a1aca23cc18907561674930801d00260f4c36c93e50e023db4a1581e924f61dac2b284788e03167493085a10b3e0fe4b8985110ed612fc3804f2384c64d6c2cf859d013600742018055050e0a1479196b12aca499c9378207020203443a7874d07f25cf4b8c4f23880606241d5805524c2026c00e801307fe0f4c04491d902fa4eb498f874f0ea23c8c141819503d203747b6c48508c53c8e15692530a223afe25f8e2b8aca11a270fc09b003a004c2028d7b00aa0f4c044970523b20aa49a4875f07f21b642888359023e34b270dc7871e45384600e80132721382e84e84d3214d38167d584e51f4937666ec8fcd09d23f6a6ecc4eb09ea467a447c2ff045102765cc8f3309ba3cfa04dcdd90c9e0f4c02a80350042376470285b91af6100c2028e0b203645d42ec8e110bee222444791ed1042026c04e4e118d7a1adc85d8ddb230102762dc954f1e5d026e04e809b22b230bc8244e0b8ca63762702c3ff1c0a37642018653225138163278dd89bff30bc81f4ddb84c652e26ecc40307fe10146ff8ddb017a37626edc05507a6) (q (ReplayFast.packedGroup 6 0x2ecc477405181de036c02880ab27b20b6c14693a11206230c0d98921123124e62d785a30d1924862d7801b0b4616a43c386332da62f341cf83c30eb21cdc0e882ad047e0d1c345491b873e1cda48cc2bd124106ce28081b29187246c1458ec8836707bc46181b3057a2462461d24710e64ec415e891e851b4e84146441d926223c44a596b312990a3643581ef27b202ac06d8903083a24e44a18931018e0a344a688cb118615344a3428d8ad24ec4439887d248e0a341c18c37123623c44a38191187d0a36a47951f0519230e6f98bcd11e20d44461894a9273036c481886b031e57841c589390a9a4d6249cc56907aa0f5c49c893f10da25c49c9874d0a7924e64658df3179a24e447c831906a256d44b7441d90d607bc9ec80ab129224ec82f8975083a06cc3e0880323ef0b14a4a505f803e0f541eb88cb1be60e7cb3b896d11f604a41c591f69207127424d895e85b74f6406d890b120e240c435890520be244424c82daa0bf49c41058383073e244c3a4891485b74f6400f85af10d60b6c48289071222481448983512a062f344768915063e0b1420e905ea40b3d144768df3176624527a2c32d2b69240e15e890280a301447014ec987aa0f5ca1c853d03b21d648f94e038b46005410d491b87aa0f5ca1c853d039a243e3a683c28f7f0e3c3df48cb87aa0f5ca6f428d928e062ca1c405190d6036c1e883d5051a4f64233863312c624544a6893f0ade031c24d81ef031e0e94149805090db2454480814102520c7cb574051986e49c44808975187e1df4028887d12d6569c97e89768d371e1c1cd96ad25650a361e883d507ae119c2308625092a488c20e869b287214f40e681d90e9a1d641e1828d23e51a6e9ec877110d61a6c0f7886d12da252449d838f28a64b72436c58310e6226c96e8947072e4dd234dc911120e243c0fe8e02883b4f6420e45018a02154c2ac896c8a0324442a5890e883b21ac20e8911120e24142a58bb3121e244ca1c81cd290910762a9855912da252449d943917660734a428972851f156c2aa8910824f3d140728ec881df0f441ea88df0a021d443ac80ef1212049c4aa920f11be14043a8875901de2424093895503de0f5c1ea853d12a602ac20e89590ee2154c34d8625240a0a5c1479381039a0dfc4a0469b87aa14043ac80ef1212237c3a8812712aa0f44992441d87a20f543199324824f0f5c1ea853d12a606440f780db129e126c3be854d0b0621cc923812701561074a7097a712b110763be854d03de036c4a7849b0322160c4399247072e523a093c3d107aa119c925846081df242406d894f0a02237c24d80c70a8e1d7c93d886d12aa49a4438883d26de21cc92381fd0c6a1df4aa988cb078e1a6c4ac85610c66254c20e8191123602ac07793e3035e011c013812717cb1e443d180709237038cb52838327051a6e46f85470a021d7c93d891b10da255493488731136491c438877d03fa18d41e883d50e062f941cb869b12a6517c312933f08c52f9622e845317c921b62ae89530ac62564374890903224b5c2a3839710da4d34b38895090db0f441eb886d10ca1f2445981b12522048c98548bd87a60f5c34c8697126637844a8450191be140425488bca71304bc33f9654917b036c4a7849b07a20f5445e845f08c6158c48489590b5e007c2d191ad0d1a509245ed2d70c4a18cc4ac8771117a02ac22e828f052e24248f981d903a250e42c789532756154c9c08940917b18cc4ac87710c4a4b5c1e883d508c2151c2ae8953121206443748397025e5042280c8df24f6246c06d894f0c6e126c4aa81fd0efa242428088bd12b24ec44388873248e226c5f28625072e1a6c9ba895297cb15641e883d507ae4e2423148bd8efa036c4a7849b07a20f54319845f08c6151c2b080ab12a60644ab6450191be49ec4aa89090efa07f448d80db129e126c1e883d524964cfc28084670a8e15842c1895310e604bc92394f92d4a0e0c9d989408a030f541eb80ab08a61404a6f89528a031df40fe80db129e18dc24d80c70ade0f4c1eb81910a9a34ec9ac955310e221e41c193c7276625041d286ed110e1e7c5f28501027a22f299fc955121207f406d894f09360f541eb89590ab24ec44399247267e4e2605581b312824e544a983972a3d4cfe06d894f093625544848959276221c4439889b248e18dc0fe924b0efa0f441ea8467072e159434dc0db129e15bc14d83c707aa0f5c9ca89410dd6063c34d8305180624cc479958712ad492e0fe80db129e126c1ea83d70c4a18cc22889590ab20e5c99f93750dca492a9c1c29904ea25029b3c3d307ae4d1e0a6850ea66b12a45ad53258952117a97ec6a52ce14b761c794a8a5af07bc484527b857a237a930c3d507ae1bccbda40db8c8a036a926c9410dd24e544a9524b8a7a254a06dc3d307aa036c2495245a30644dc26e9198a45b099c99d522387a20f54907c4a908c148163a884550b1d1ce606d8738a3ef3e3c7cb852f1f2547d6712925b023604ea8e8c347077d46a61a386a70626073c91e51958dd24d343b7867510ca5a5a8c8c6690989461e33a85272d7d46168eb9436a2631944911509d857e2bca840c665099541b653c8a83176629da810d12522ee13d47da43738c3e0dcc141420984125a7280fc3312bad3db64d982b715a135261e983f529fa3522791c68d0db1) (ReplayFast.packedGroup 6 0x242406d894f12aa125caf0401b81b6007c00a83d307ae081c9ec80810262006c93883c3077a1e2c18c80cf1216244c47689151222125c105867703f23784251890c819f081c1e1875126ba09ac2d785a30f161a1c93893d90366033c4ba89732bc623ea0d9c39707162532067d3d9019e25344a587b911e1033e10380cf17a206cc4bb401b840e033c2d7801b0b4616a416d878b290a48f411f9579055a0a2c3af922924de103479142db802a007c04081310b5e4f6416c80db07a20f4c16d89611226252c47f83a5031e07b4094880b127a0b1418f81411ed23d9c2b785af0b461a1c1ea83d72ed23f1c7d884d108de506a16dc5a30706005400f808102624f640d982db041506cebb485af0b461a1c9ec83d307ae06cc4a688f10ede04bc293833903da53b420e8de1128906ce2d7801f27b20b64405832903662402194c18f03da04a47bb82c5127e1bac3b793888417241c48a8bb3120902062d7801f27b20b64067801b0b521d24040823f2af20ab43a892670516020c9144081819e4e4c61b80810ea20a2c9ae40ef8c6603ba0b5c55f119503be02883d107aa12aca1e405181de01440b583290b46005410d820b0f820c641a8834f122623b434c877703ea5b723e0c20b01b6242c24d8547078a24443be87c1179a24523e0c3c512220f5c3e0923b290a0ef43a7891307060c847a2965d11da1474947890c8f830f14488820311da050418f8af88ddb090c701432982d60ca40774515861608fa194c5a3120a005416d416b81de0144105854701b60f4c1eb81ef02d64f6419486ed0f9a202c49a89310ade031c1c68129074a063c37581b10f821f1c3cf88bb027a050c9538937127a1a9428a47cd8b46005416d893e8ddb0ca49ec820b01b605643768963129a15bc43646ed83de151c37689430ade031c1cb831f0f9a06444a3855d2dd22522472c60528b91f360a083a70f9a5182376c1ef0a8e3252194d3d90416036c19480c712c6250c47a95030dda2ecc4b04329a7b2082c2a383290dda23bc405c86b1c051bb60f785af003e540c16c86ed0e9224f449f89310ede1ffe375838f27111d261018345029634e418946ed803e0f541eb818b0322063c4a389310a8a0d140a5920c8653036c2b393d907aa0f5c1d38329031606440c78947129a250c47885452a061b944a583970ede1a64953947f1165159e1e983d70ada15bc47a934712b50ca69ec81ef01b60ca443e880b2a061ffc09e814511ca1bb4a818567071e1d244b98c1312c123961e983d70a1e25123ffc3a70f3e072c3e087ff101223944a6839724f123968fb8977064256aa405c3a703de2404478838f1016072c40491f6901716bc2d185ad0b520f4c1eb813d028a23dc28a86a50e9223fa194c3a705fa4f640f780db0b5e006c2d185ad0b520f4c1eb880b0f9e04f40a28329047e1bb447288f111ee4e9c28a826b12071d7c15448e5aa064d9c4a28bb312d11bb6480936712d5159ea818145027a49c41c18501128a1d244b4450187a60f5c28743299016159c280832923ee23c2194c3d307ae4e8c9c9832912cd159e1e983d7120225ac19493928a03140447a88f109325782280c3d307ae4e4c24e874f0a2a57844a243298e9e14520b5c0ef0f0e0e7c1e181cf179a0c646f993d900a2158c10581ef0a8e036c2d785a30b5a16a41e983d702d602ac2b085670ad2127419488e511f223c4a8d86ed0efa18dc93483a50a01239609588d98a4a58f22b3c1ef12be252447d856f018e0e940c7856711871f349f1416b81de1e1c1cf83c3039e2f3418c8df327b201442b1820b03de151c06d83d107a60f541eb85610c66118c24a83290ade031c0b5894911f60e940c7812b0ace506c28d850f12cd159e1e983d70282050c49d8de112cd05ae2b3816b11e1159e1d2856f03de16bc2d185ad0b520f4c1eb816b11f2546c376877d0c6e49a4280c8f710e21454348888282d70c640f7812b0a4a15fcb1e88750f7a03940b5432987a60f5c4a1895f12ba23d4a8d812b0a4a256cb2c8de11269082e19488e724e20e0c1e2831927b20e7c46788d911d6063c1058771271219fc0f68567119a0d1446b4329919e07cc06d88e10a8e18dc3be84970b0621cc43c9247065223a43c580db11c215bc1e983d727b2540c46c88cd074a063c10588870d2214048e883c311ae073c34f851511c514061c1946086531df42a388cf03e6036c47084970b0621e431b856f07a60f5c9ec88d9074a082c44386990d2e235c6f088e284170f541eb86e50dd61bb447588e50f0e0e7cb56854480a303bc028820a85b721ac10d420b8416235c16d86a7068e1e2c36e91d1073e24e2105c2db04160ca4a8188cc865323449d088e702820ca4a81877d119a4cdc467420b85b61e2c06d88e1290a0d44a81820b03d607341df88cd11ce50e446783830efa125c47281910a9a04a497d42db81b6238431b856f11d21ddc16d8b7d10d6235c48183a70d32220c9d0887111ce125c46195a7119a4d9c1a7939311c64a143c3851d287223ac280857c85b723a406d88e105b617d4468886b11ae4e84a2e88c311cd240e2d7801f07aa0f5c372853d11ca1bb437488d911d60b5c34d48c380c6021c46142db85b64e8447342db8b5e168c1e883d705b6462c89f84dd0d164682461d39f11990b6e2ab88ce851b1ddc3be89728367)))) (q (q (ReplayFast.packedGroup 6 0x25bc4b0897701b615a43748497110e21e469d471583da0f4c1ea8493074e14a4196896d12be25d42b581910c6e1ba497688830196203c38a892a8acf0f441e983d511f623fc47c88f50ace24043bc81f30dd2202c20784630be2189424b86372aed202e24a8d3b28fe21c22afc56326ce4bf42af88fb100b148c47f44af895e12a43a547ff87a216a41e983d50952118cb558411081e021c97747d3a8ba181415d891c8f9f441426890e48f9b145c28d88fa8f83103c208808716f91ee628d88fe8e970f441e98411081e181496243a5ace21d3c1e983d7074a143a38ac01b2bf25c7c1c3938712991bb61e983d726ce4bf46f088ef0a4e24f22afd2fd0a4e14942b189728a0307c40c881b0883b1ba43ba8712878f59c4287874f074b073c93b4145813a3c72077c6a70621020604083d101de380c13382632272427c0a2913d05d60e9486e414581de0f440408e0304ce44e40a283a585261bb20a2c3d101de02047018263213e16bc86e8501076a1072077c5a3002a086c0a283d501de43bc14983d5028a0204133915f0c9e4582077c145010216bc1ea8383078e458c6ed90af01de0e9420ec0512f0e4a021e3c14507aa02042d182ef1f5e0f1c17590ae878f098c92e41458abe1d2c0408715028a00b400f85a3002a0f4c10d93510486098c12c829305120f1caa7881b103a1ee48f687970f821fbc94a841d1b011f06821904f206653dc82943c7878e0f4c1eb910d220243a48848ffb207219642eb829d0fa5157e2af80810b46005410d801f010e4a522afc7150512020466a82930e960514016855f07b61ee604980ab1036208c8f687b5016e22647768c2f1eb91d2e04087150b5e16e4701826704c62e54864829322120e941da80512f0e519a38ac0810e2a16f42dc935123351c5638a8145012600b42d1801507b6206c41191e30f6a02cc10d808107a6090c13382590c9e0adc8a794f320491c560a28093005a02041e9915107b6206c41191e30f6a02cc701824304b2409c15b94f28a030f4428041458b46005410d808107a2099c0a28f1d22720f4414a86ed8c9e44ea0a2c081010e051400f83d7252a157c1488f3309be3b722afc3d72202137c7ca41458abe020404382630b5e007c1c183a5236a5e1c94092950289157e04082631e0602041338263052a5cfa25dc56d0ad612ea20ec383083914061d290dc894b1eb44128bc088df1e2c9334461a866159220ec3b5293601421d4c0e5012616f452c43a587060ed402883298f160efa16dc25b047d0a2e2de886e81031bb404040efa15e0ed487740db8c7218dc4b080db12590206040828a818b55fc038408187a60f4420a8605289212a414684a1095617c424a80c52366020447382b71255020604082b72e4224b443a88a701de1a4434b9671125103be36386bf06322f3433b892e810315a447088e911aa18dc1d480ef05b65844ad38081119a37cc47542db90ea21c443b88a7113a1954363870506322f3447540ef8d221a5cb3888e2818b0f4c1eb801b057e23a447381ff2c2621d4453966d11ae378406288e301de2332145d4490956234415b8917057e006a105c7570e9a1b720e2c5db038905161e883d7261644f409ecfcf09be462208cc7570e6103be19f8b86818b16bc00f83490456501c978827505b102062ac88ce80a304f44aa8569018a01444ac801b124e0ea41e883d50102253c06584ab051603bc48481f30c660464231895101564d9c0a288c311e5046607782db10e20462077c05112b249844a9813d01de255208cc13d12aa082c479851f02860a2c028895924c2254c08c858085b70314040828b0036249c4a780cb027a25542b483a904161e7c0a188f2851701444ac926112a60644484420b818a12ac041944881030f4c1ea8080828b0f4c1eb8de126ce0b6a09ec0c500a24d4c4ac40ef8a9a2422028c0511211031600d91b280a30a2c00d892707520f441ea805112ae22f43b7820b01de25541d2838f083a220c45980c503de237c25680c1287a118431285470e2903161d2805112ae1dbc145820b0036249c1d488bd01de255420e88bf100a5254161874b031e03141ea83d70f9e04f4194895102860514479893308de254c2ae853d0eae4e3418b8349262511be00d8927075201444ab88bd0ede0a2c10580ef12aa10743a583a5031e03143e7846f06520d8c38185532d3111be0778955065225441d2838f00a2255ca9889530aa6465220ec56b0ade254ca98894e874b0e940f688f3083a4d9c4a8441d80a2255c3b7820b0036249c1d488bd07ae0f544a093952d2a254a1d2c28b07ae0f544a0939512a6064402889570ede22f400d89270752082c2b5874b018a1f3c194969512a10ca609e850085b724cc0a088f285170f541eb86eb249903be105805112ae1dbc45e801b124e0ea41ea83d70ad207cc2ac80ef0b0221c443c8887295e4932105c01b0c72249a077c51d0a5225449b388f2818b006c49383d307aa031406588df129e0206252974080a301444aa81f30ee60f541eb8081272a2504067c18f0ffd0206028895512a6020497e8950810315640f987730a2e4d349f0858080a3014425788de80a3470400dc05101de006c48483d707aa02049ca89530322256437480cf12aa06ce3b9839703e64e22040c081019f23f4028408180a203bc00d894112b2) (q (ReplayFast.packedGroup 6 0x13bc6b84c03a7b6343a5efc6d50d112f462aa8a0080a3050c0284baf9a260b9c7174ba9856a5c325cac045008e31da5c3cd711afe33f25bec52325cd22e61a686a7197e1b842f19379047a49540c244cb899619843778732860322ec40688b910b60c025abc5230a4a28da57ccaf90a4614945144af9944e149c5824aafab8e511a4bbc1650226472465f813692b325640a8850e92eb170c36a8d6a92e748ac9ca4971ad760c5a4b7c6f32b9925b635286dc92d724640c049698b861a324b3c05d2a9925962ff85f90b61258e10e92bb0bc632e24b0c0d90041257e0fe8c02864f0c9cb8f495d8e561984b0192b292b7126cae949598a1a511c35482d686eb0dd41d049578ebe1d4436d482d905a07124aac5e30b861b44903975312a7187c2d849518cc6174471282d5002608ac10d494f8052533c023882f0f261eac44480710a4e532a4a6c027186114c62f297148a0314040994101a91203f42984015802a04024a5c0151af5252600a943a928f005468e4945802a3182300c0150c01250e00a97b092830054bca419b802a066a49fc0152e4d24f600a974c927700549cc4939802a5dd249bc0152b3d1c5e00a8716926b0054a994933802a4bca498c015282524be00a94a6925b0054950492b802a4f4a05dc015017524a600a931c918b00544624927802a498a490c015244d247e00a9240923b00548ed4919802a476248bc01523b9008600a80208b6300542d8480f840a5b5a3fec5252b110c0e409880f0ffa200c18149158cfe155438948df83e6237a1b5c39506d5157e0f9855e8dcb13943724913873a4eca488c7671751243e3c591d0921b1bccb30490b84b25dda03ac19700e92426350971a806f00dc63c4907806e35a2482c03717bd240601b8ddc91ff00dc6eb48fd806e32ba47dc0371a0923e601b8d2491ef00dc66e48f5806e30b2479c0371bc523c601b8daa91df00dc6e548ed806e379a475c0371b2123a601b8dd291cf005498a48e58ede588a471c38f283923860f992fa91bf1dcc9f648d78aa6595a46ac3212b61059e0f98166860b07b418248d18d565c92467c3972d6923360f6964691971dcca43485d8ef22172461c4ed2be122fe1c28aae917b07c4b6748b5a692577a450c0371a8521b60168caa903b0d44194481984064ac2405c75127a9201e0a69716900b0a9c3ffc75103a248ea3e9c5232c3d140607e88a0883b154c280436b8aa610720d6c311061e1d3c0d6430386d60c0a3e6c379039a243c1bd47c186a61a223a5c1ed292a1564404968f10f205841e84715936a26c428e89b28ddb1a8c2f7413da61622d4b29813c8dcb13a4269912e8d3f139427184cf226916be2a8855b0aae2eba2d6cf0d21f2069c7c845a983e607c40f789e68b471644b8240818c0a086a00ac015010116061a88bcc8acf4e1c0ec88a882671a7c099455f8aae5a92283c4ad2e390f8e302826887af479c94343d58f1259ba1e9c6a706290f463b98580878f1e2c1cc83be818b00a406243018966141c0df9342851f1de42be420990e6491cb524133896658ba06dc787272501460fc9598803f07fc19984a280370e4c1998818802b006c00a936725fa159a00dc3d307ae005428781cf003659c43a7858d0dd9005600d80db00a24b341808015026625d200ac3010036036c02892cd1222007c00a88cb12da154410441338036036c02892cd003e0054147820880a3014406d801f002a04e409943018a2e014215cd64f100d0a363c3830080a3243406d801b0b5e168c1ea83d7051a259c9d082050b1a0144b7a876d0e9a1e140f889690a7a25ac3428965072a156c33a95f12cad0a36486801f002a155c104c13900360f441eb81bba3563e9426a912e8267145c00d85af0b460f441eb85192ca625cc969868481b7036c48685ad0b52168c2d788f70036007c1e8801507ae04cc09591ab1f4a062e2678fa081b7006c06d87cd02d71e2490940db8a36146447f401b8316036c00d81bb02d6114c1e883d30f8105ae146891f2a060aec028401b831605ac3e6801a837705ac28b801a8317062c06d84532d5608243a5418b82d6006c06d80ab0a8e062c489855d2ef6158c4b7805112ee06440f8934d072a50520c5c16b0a32006a0b5d2fd07a6036c1e88453081e10441338b7c803705ac00d892903160adc471418b8316259c06d83d107a6114c2088083078d062e0b580512ef6036a0b5c18b12d605ac2b1896682d705ac1e3418b921a16b42d485a30b5e05ac47b81f701b602ac2a3877507c505ae0b589670572157a0b5c0db0e2a036c055854712d21dec199818b02d624340dd8964831725a406d80ab0a8e25ac48683930cee0ccc3bd83d507ae07c49ef8b5703160644372854512c90ae6146891d0fa6020c15c88e28f73382c27484d121891c5622996aa895f075c0c140db81b612bc28b855f26ce159e29288048abf148c4b444af81b64bf42af83c78af216bc2d185ad0b521f3429288f6851b021c47240db8ace0a343ff84af078e25a406d8912878f16bc2d185ad0b520f4c1eb8527078e23da2b3c56712ce1bb697e936712e6149c47d45678a3225cc3e6855f803e168c00a821b02720e961aa8ab0851b1ffc28c84af0f71036e1e996710ebe0f541eb850f03be124c0eb87570a8a1bb41d3869126ce4bf42a3855f074a159c146871512e6) (ReplayFast.packedGroup 6 0x32643b48d0e8c2f12dc36a838303c61d4c0ea93db1bb6099440045978c2e0b9c2cb8d5b2a1a351c26a8d4a900306046cf45978c2e0b9c04081e703c607540ee85971a6e54344008d26956f003c10d494d83ce078c0ea81dd10031354694472f84d24a0a2cbc617156e133425a82e70212084c3b281e70b2e098c6ed828525064d6c14891f319de362c2ce8c51121602441e4802f1002331c6d4829d0492013452d45978c2e2adc26681090426079c0ea8baf2a1a0a4465c80fb0e5e4a0c149812317aa078c0ea81810492165c3278bfa8e5f07540f186170246060462a8cb88b2f02c41af804518b2165c2dc85b5184235d46c2894d088e1e8c3978d6698b3011425a85710aea31646108d7501ca057c4a6898b130e1eac28e88910bed316627584df1bdd31560f38765043a0ab40ea829101f602c41af927f290a301e0968cc0975f2adc26682c30526193c5d74ab785ce048c161876503ce4d442e38265050a0a44941821b052647cc0078c07156e3142603c1e303aa06046034ab782462f545d78cef1b162adc6004c0781620d7c0f187610e561b54343835d0b4e4dda30bc0810c2e31846318bbd896e1d940f381d526a209941428bbd052231548f98c59180e03ec14e824701ca269a630c2130102542c6878c031a4e0f3c0869351052631dc5e48291050a34cc6518c15199e01140128091176f4ff444b4769a7b634da30bcc6b010234649ed8d0f18d512e62e3803d278225da040c75303aa0c6491d8bb726a2079c0f18761097205fc6308c9f01f602041898769190a2ef4603861702c6039418d897e8ed3078c18c876106262edc9a882df18f22f14072815d049725fc18d89828103092c5db85c70ed21d943ad81e70ea602044b1825b0436003c009823d270e3892040c24b0cc607545db93510972078c18c817f0ea648ec2e38761062a474c16b80130101327e1258bb70b8e0c643ad81e303ba1d8401d8291050e086c635837f04b60b7c18a8c9b19f1318625c824b176e171c9a883190eb6078c0ee876107060ba416e83b518ba198c30b803b050e086c1bf825b1181185e5de81d503c60c640bf87532476079c2b88575180e03ec07289e713c6260c28f861689731d4c0ea83192476092c5db85c726a202c41af875b03ce078c2b8857503ba1d842b9803d2782385c18a897706fa12e416e83b5178a318407d8c0f01ca272c4eb89e513ce278c28b850098c34d4401e85c7278202c41af8977178a15c42b98459052a0a1c67e8d130aca332c014860f186b1c0c8f544b9807a171c9e080b106be25dc0f38765055a0c643b081e3062a385c3a981d524764d446538cf905fe30d4a51424b976e171c9a8831903ce078c3a981d50ec2327c10e83150496497491d84b905c20bac630829101f659946078bc501ca1814a344c618ea6075418c923b0ec2078c18a93510eb6079c0ee8bcf19f2512c1bf828701f6318460d44b98ea6075418c8bb7049648eca85876103c6327c10e831526a21d6c0f381dd180237f425c8d5b05ba3454a25837f050e03ec6288c6181ca1b74a3444b9879e3004022821d03ce1d94156820f0aea07542b98291050a0a4c07d8c5119de38bc01280e50122225c14e87e5138226fc25c879a84970c643b081e3193e087418a8bb726a21d4c0ea817f196a33746008c610496287c18d923b1445337665a92830aea15cc17682e118e23174a848c7f89ba31fa65ac1d503c62edc9a8831902fe1d8464f821d062a1d4c91d860523a5327e5db8cb505da0b841758c5518ee599464f4c558b8e1d940f38c5518d6096c2f18285043647cc65fc00f047932d65db85c70eca079c6638c7704b6178c64c821b05d2003c6ad93f904792ede26684b7196a0c643b081e3043a0c54687875303aa060c3708bb6995f193c6894c9d8d7a4fea64ac6e3047d31e667c8291181d318669b8c61193131de2e3825b24b931860ae8c0097ab2f54017802917792f56638802717a915de2ba8577187d0b6e2f182da987f17841fc4c3583ce075464e4c31863e2d2a30bc1e703c607540ee8616982713fc9124791934a267c2a589a08e5f024c3c846179a522fa40ae8c84886b17f42d840b18c2e30fc05884db099e1cbc60983fd0816078c0ea85730aee32146cb8435026a00740c384070daa37549f5846d0b5610dc6d94c138162136c25b472faa4602c630b950d016235c42718dee8163185ca868c130e5e101c22780b118691cbe30b950d18261d4c63f8def026a15c43b085771b9a1cbc205808302f6133437095271a4d1cbe30b950d187e304c3978c7f007e04e46e6801d026a37e40f181d5030e30c46c983fd0c9a1332618d50d1b9a15cc2bb83e108da105c6d686d5086e16ac9f54c139aa2185a397c63318c1185e63085470eb61d4c2ba85730aee1cbc6188617088600742638c131bfa135c6c54c1389b2304a630c5710ae616bc63085490a9e2b12630c5730ae216bc5608555157d30c66188c7718c230fe61f855118f131de6e484d918ed31e62b885730aee2acc2ab8b9698c311b463084d9099e384a63bcdad2a1631da630cc6109ca31dca858dee98c337f46ef8da8987f15c42b98577156a15245594c3198c230c4a858c3f18ef13cca904c3f993237a42788c3e98c3136426b8de9187f11346c54c319bfa3734277844d1ae130b603c80209827))) (q (ReplayFast.packedGroup 6 0x7e464448b183fa257c3a088b09707153c5c14cc3998601c25a5cb4b1a062e225e8c54917a10e069c583811a971bf42d84d47826a080c3b04d45876214c49294d4381ca01ca677ccef1cae058476140b9a90602e269fc9432d9134e6a88856108d134de26f84f51e711d4e3a992ae9a673b5c77284dd1db534a63278f3a9a4f1c942664d25958e15545614d2389ea13cc89b4d1d89d613b427391408d5f1abc35585b09a3340a4b1091529a2b250c2a1c19b0a85187630e84cc9a2720043454d0f9bb244ea683c6cd0da61332682c12111cd340e1968a5299bb058c66e4cf9813e037235dccf91a06445c35d91089a071ae435e910c9a032f2c66895eb1aa533f61de83bf03a24eea67cd099212a1adc8484cf39e1a03a40728e928a2b17ac28a4cef82c605747e64cdd82ba3e52667c7830e61332e3ab874d0db5331e089866685a30b442d84cbf927a15da65cc7871b3532d640085b0996705f40ba81e8995f004c3334535ad8a24ca282c1130041140e43a887110b6219428185050e8206fc29a47818b9e1e02653c12d025e25e2651d29929b5327e4a18c6099330c845a54c858336150263fc27d0c4531e64a1853c98e31c34385918098d7245c2874c638ec61d5436e46678cce0b5a630c61d086d317685c908f0e1a42f262cc42d0c4531564a1854298a3496c9b2950883330664610c1950041306e0ae825124b130560128cb2981f19fc29185552331300e0e8939c98030ebc0a581e891730d343538783183a1b742fc85ff0c0a00542bb863f11712fee29292f897d30a040cc93a897ab156c9534bcf88ee4c5a02dc05b00ae07a25e4c49713152f1608f866d1bf52ef68df8072976f16dc8f041518a224a3c0a88136975f2ebc5db8fc709de3e825dbc4d709b23eaa5d7d5011fa92e5605181e8970f1a9cb14450b8dd60e3c2854afb86aa06124b3c6a50dc1254e1d591a90eca199c4a940818102259a4aac08112a914c6040853095730204bb54a2581024c3a4f6c0811d7d25360409080811702040454927810227b2446c0812ebd21b604095448ccb0204332480181025d4a3b5c0812d211d9604097728ec30204aae475b81025562333c0810ccd1d4e04094768cb302049de404f8102013a2cbc08124bd15de04089268aeb02049034573810247e22b8c08123dd1336040876a83d302040f444b98256149ca3c44b783e20e1c9ee9302896b294c28b8a508017002c29296248017289428b8a26800b002c00280b28847166421143a9872a4d5a1afc49d15f50bce228841084bf10442f086068447168430341e38876104a0eac5a70d1502c613292828103088c60180b10102078c3a981d50ec2097c031818105e64a0c1498265099a1b6444685710aea299212fc2f30446300c05881e30ea615c42ba81d50ec2174c9418df704ca2fa40c0825e85e7088c60180b10b2e15d42b982f31a2a542496d42f3844602041c18c03177a165c27084f5170d097e36c8a6483cf198cba840b1810202c470b835e83bb097ca7840818b2e12e4040950d1afe3452040c4b90446165c058835f010234546838cf91bb617445e281dd099a079c67e8457195d079e1118c030b2e137c62e41dd8446300c2cb8c5d004e042c1e782652506086c67e800f007615dc6078d01034a011c0ee8ccb2a2e0a2468183a91a25077655c87ad10d902063ad81dd01020dfc25c80b106be079c22c84570531079e1118c0325b6088c33185d10cb1020604084b90446079c3a981d5050e0bcc26684b7096a376c1e180fb197208740f3876504460ab46ed84b71806078c0ea8181180d1fe60d282f781ca0bda3f8c2b5133112d6143826b0446300c9a78c510fe2300413184b48fe3069401580931bfa042c1e7822318062e5425a8257198e083ca7244b5a5064b6a179c28704d612e41118c0326a209949418bd505120bcc9a78c511802362c1d48e2e85e7088c331975a810312e41118c031a8e31ac6ad83cf0216198cbad8801050e306ca8b8d3f0126088c6018c6b0972356c6ed8bcf004e165c04082f30fe21fe40f387530aea07542668cb9096a2e54127820f14b61e6c14d87db28ca50d41e180fb2ee1200625c8d5b0ba2198c111875b03ba0dfc32cce2505aa004c10d86178696059225cc5730aea088c60186592a1212e430b84b68cb3165c67c82ef18b912e625c861785de13846a344b984460994601928318fe31c2111c59701021d943ad81e703c61d4c2ba81d503ba1d842b98cf32a12349c1e784b91a6e196430b8d1905de318c25b935118ee2f2418a8ca3055a512c107837f2a2e0a241438d231a661cc460a80fb0b76183438480e5243a275411189c68c2f0a14040861726a22f242cb8cf32cca318c01385730aea5424693810b0b8e0a4460a83cf0eca079c66782931a6647cc3b48ca304b6178c65f821a8ed302441088045176d185e04085730aea165c67995091a4e12e46a28d36897302042cb8cf30cc61d840f184b91972087418a82d700260b54058835f0ea6174410d86170e561b84b8046178eca1d6c0ee876106fe185ca8b8289050e16c413485ef07fe100c23146178eb607749fa44b9810215cc2ba859719e6542469384b9129a318a25cc0810b2e12e467945978102079c0f185710aea07540ee859705ca0b8c3b4861718c64cec25b93511a52061c3028a648ed3) (q (ReplayFast.packedGroup 6 0x36163af8d8499330a1c1534c899f2a3dbc1728fce98c30b64b62886c822f045c86246ad8d5a247a339d261258631842048672975f32245d784f3193149de3c487850d112e963c48ba4a4bf1fb41605135a26a289a8fcca1f0636288a89ad277141119ce63084ab226a489c89a8673078a4d6c967925f12b647e48d092188ce71c046fe80a5025a19ca93bca212bc228aa80fc335203d462e52583970e5944d689a918b26b6376c93b5135a4f244d402986a5006a59aa93cd4b900a60d74a23918b26b649de2d091f6a4df544414c52638e361a32930c4ab18c10ddeadb82d906ee0a6270bd1c70cc6046c08b8e1705a928fe27e92ae863b0c7451f4add866a0c7c56e520da402483251dc335065e0c7451d525f806a4cb492cc28519f9493615e8ca6a4971b5492052498f061b6a8d0c339066e287289fd5a9234244fa920c22327d548f69a8840ea44f00d497b935b0ba21b7a7d0c7871f41488e6c88e2f8d1a1876b6288008c33186430e46678756199c169922305ad31869a88053244d0b3e16783168fff3184aa88764891b12343ff848a9bfb38bc6fe833106722bd2913d283081d2f263b28d02930b2f244c25223a7b25b1290ec48d091651bc0e881df2735457e3c586a722bd483e30f861b1a0d414e829849d092e5e3c4f0520d8252235a903c3af0d4e27b2446d36111194686ad4954909e246826b8c3af1ae1481687c8f2b034a3eda8fccaf9057a0accae25185a30a51ba8d9d1b305765a228fbd2af027908de13c8236a3df10a461d5139a2723f2c27a919ca00b0af480251e18eae1d3436c51dd9e7a069488551db89221d7c3ac866f1269088e2d38222a3b3135c8c451d5adb22baa802c2bb13cd1f7638087dd0015256e4ad9004a3a3127424d8b6c959326a415b8ac8a3830acc15e89c6935f4674124902892b70acc15e89c486bf26bc4ad835ea37f24d424851b5925a0ab28d9d68905662a2289fd14509e644fa11bc2370b614656357893a955f482caab8aaea317004c9605187ab8e458e2f688b499431fbc8f48ca0a2c3401c1249138a2bf0d1cb9948b9875e22e225cc1ed0971014628f80508603153c18049158ee624523fec1f90ff90cb63b7832c9a4713b469149478b3e251a6b0c03d1ac12fa60f992a281a7034c5f44b7d8ef22df28aec49b26a901d637b8074a2a701fc03d802092c708744b14d0983be34226a4cd492e2d296e1078a5a897b07b425e4a5980522962196c32d230d1d1e3bb8746a29b0e5c9c44c81874e3202708ce11288d08061c58200a09b0e3c8ea476b871e516a309c6130ed5408e532826e911741348a6902322e2222c8ae514f868227a289bd215046e508a89ac01125c1381601082d1832a0b426d6c4e31b59347689a8d1d1c0944d689b913d09e63e8a6d6c4e91b593fe63318ff8a1df063ca305053a0a60e4c877512f923a0c4a6b0cd611c11326626d8c99226943be1cb8aaaa0a72b141c88b8a9bdf3a6412a910e9697414c762919d227a57ac8144a6f8cca1442529c2852e1129265378a491bde29c20b7c16f169528f65298331063628f2168c2d106fd43a67f782471d09431608d81e8995f32bc10d5081a12a095473c4b67829a2d9ca224dbd9fce092484a4b678ec6223254fca9f07220e2c5b34a9f95560e1454f4adb95b62c1c5828bb315cd1dd61a883a087471dd46de83a2a0bf2cfc5888b3d17662c72827c6770d8122feb16835885a309f4168837c81eb22fc07a5043ae1e2e0281cc9170a213fee14392892ea132ee34b8cba99134b7c6449301175d29ae53584cc91bf0e3c46f4ff98cc2048275cc7091d713f1e97596789f5f1de433d969f16f93e9640093ea9f431bcc2664f698eb21cd27aec4f509c2436a79cc21d0476258e00389629e6734b4ae38de0955f2abc69647118eea1c449d294729e470fd41fb8d149e3b57ccb044edd83ae02a448e4edb899204f276bc37f032a199c1bd4ec98aae1554541488d911a5db42d84ebf821a0b22717c335065e0cdc52a4b7f8b621ab63568b7e9c53130c09d4e17875a07a2709c0150e612b062a48ac080bb01740a683f89c171674993488b8c220254236888b1c51380e48c80210ae2060a0b9c047008a3fe2051c1730ae200fc0f48061014600826feca23066628a26fcca2b06722c226f7cbb3147937a60fa89a09bcf4b3422896aa9bc71abc1894ddf8d5e4e326eec1df03a2060a6ebc1df23fa0ab26eac6af062d28b618f8b5c88f328b419c8478945b28b451b4dd3aabe13043354dcd8dfa1be44b24dcb8eb648e26e4cae70dd62c1a363c7770d8d36ce096812f141536b668e8fd49b570c845064da996ae28d42938b3c9b3f49240da4d97955a0c8454b4b6583222d9236ec75f0ea21b726c9c5e12ed936163ab8d849b2324f436c4d8ba6361b6c3538240945b0c845164d858c461aba6c0c6ff2b9135fe33292ae885710ac8f84d7b83a6079407d4d5d9aba482a5c3c78b170d35d612882451cc5349e00e80dc8d672004345859d0d651c7638e8d269ae31abc2664d698eae0dc41894d6787620aa48f980571a05356e02b823e9aa31e0c3b24d0392c608fa4acd22b12b132662788bae99132ebc27a92de986304840104a539862294a30ac6150df216c2535ca6b0d5a16c25c4cc991711140e281828e96ff0fd42f744b5896a149428d8b7e92bf) (ReplayFast.packedGroup 6 0x1f3e86d87ce96973cfc76280e51695349e92a87611a4e04e29d6d7630a325dc276fd2530559394e72980e51dbd34ce72780e51a654eae0af8d42a7532e3415f8a06a74f04d40dc8c072dd65d8a290c5212ee106e60dc87c2a74b04d40785299a532104a481c28912054e7e0048a5897970a245e545ed8bda017c9cf4bcb852a2f2a9d0c0392cee339c0888378a73f461c45a9668a73b1874345539b870a29e29c8d18727214e6601e94d524d53dae9cc8f6b05de41fa9ccc2e305ca3ef29c8c8c50b4e22d29c7c0f506f62eba8c6c4ef1f19437e7ce84f121c940ee213927c862f543c94a810f062d2f2e86f82930c66463462686890d42197c3698bcb2075463614986332732463401e8137022a1064228869e9a035d9466080512ee12f2e551800704422f2c68050dfa31a18cc9c785cd21be2ed46268db70cc64e4410a82571a0b0a9c0ec81df1a094e461ab821b2416003c8e650df85264e3c2e6890323c258b48f981d906fe437a481c36106b6085412b82cf92060b3a9c7c5cd007a535415482a724d61d7c32181df01ae36dc28891cc9b53534c15a8da888ff106423f8414a31b18cc9c8937d271e0a4c8c683550d124e6607880f506f604f28c6c5cd26fa4a2c60c821b001e463415385a2a31b0aac1a683070d120de486fc0f501e140ee8c684189ffb3ff474c90df207657ac88753918c660a4c01e951306aa1a2409c811102260de407a841908a219a2935c2a9118a0a9c3af875911ce044c9354b838b5e2b045c182bf13414e260a8876319c54e0eba78aaca3b35bbc09b891d02260c5a167c8c5054e077c16788e6a31b463420a4aa387560eb407a4a4d872e4762284c509070a0e4c5264a4b8126296207aca4b154603d224bc497093a2782922d5c7047258ec02b8492a3b30e3453c51c789362de252ec985093629722a5c54b133d25864fa867713e5035606a8960a31b27b423e84cca2834bd4a498195238d266e24b899a92e325c41ac513d80ea0b4a896cd2d21bb4e0490549178152245a334d0dd0cd13f4648e8316911b3f440d28f408d5b1d6435646e5a5de1784446469f8dca1a7c89e84ef225944f634f91d92279437686e84e309ca439286ed10d09de4372671c14d0a2229ae3a78a6a86f75414aab837a8dcb4914372914109a24632334d107222613a486f437b86f60de433496029717338c7cb4b8397062e2a562cac50a9e2afa3a3c5f50e8d29ae3ab875f14d54e06aab950524b54de6aab955524b54dde4d0849b15694dd63ab875f0ec629aa896c4d92259488e3198631094218b49114b9d8a6216c237bc49d0a2e14944c345358a6a2e7437b84cca6df27741c389a29a6f574459545459286151233cc679171934ce6998d372c8a3c829b3c55b14fd305e4f5855913312f2e5e580e5182d4d8607292089dff39e40728efea6bb1de4abe87790d7d4bf697e82ed05c23d9297ecf9d05be41ba5accb5906362e025c4cb8906360ccc5ae4cf399e6484607480eb1c69018648c8060972b1abc9bd409f813e2e525c9c4691726118a868d2111e050cee19d92fc81bb006406e8116a19f434486b870b219d233e4db89b3119e26429abce65053a39aa9aad60501ca453e72884f51d891f0ebc787c313314306a1b95109dbb077c76e461587ea18545354f6385ca0bbc7b14d9383de262a50fc1fd03e625e2451c8a30d7d0c7618e8a1e94df03bc51d47b98f7243024a0cd930b62250453749f98cca131219dc9f90676453a4fcc983067a26320ddc1bb13f214645015353a21a437426e9100a69f09f42d85341848a0944730533fa506104280fc03b25ed28ee51d901e9727109c2b244998932148c28b8b928377148c28b89fa81db03b40dd405b8032016a99bce8102be3dfa996c5c70c0d08060f78200a64f1134bd153258312112c9d0531d89521062446c4a908210abe0a68a6b111a1d7c15795c0a63700fc3b05315807e24da989c203126d4c3e0e981e1030d4c2e0e893409af335e44da52ed87ee018294bc4cd0eb6191a297c52f19411fee94b87faa14f4bb47bd84ed214d4c0e3ad85b0a6031abc18a47d58faa2eda97ec97b136a0cfc4d652fba76e16c267dc5e319f5067e8eb841480b7005c0cf805a8dc71b8c2f691cca5f31abc18852abad724aaa036c02900d94bce9b29556a5db13a42758f8aa5cf170c30352c792ca186c30f8574a3f3511c8fd4add9e464b1a50fcadd14520c8450f4add86722b7280fd01f23f14b862ff92e0a3f7475c8fd9716a5c31b443658577100225a296fc65f0e3225a22f5d20b23ae143428785eb23f54b762268e8aa5b73a1c3838e8aa5af046c1bf52c5822e0b62961c2d7245617a2960d4992456385218ec335066e0c72951c75f28c52dce1c5839716e50a061bd837d05023082560c5af0aaa2b028d5cdcd06f506ee9518b69071e2e320c5d1ab0376139c0c54dad9f463efc26b8fc8905b36b468e44ff89fe20b295fc2790d5d27d64fa8a0509362e7a4fac497093a27d2528ca510a32146c52a4a519702149c52852bb8b3a4afa958c6d90cca25927e1cfc309a23e9a78dc4d31e35436e27484d321b53e4e27584d11f254a8e0768aac9a7334e423152a19c2a159210fc3f1043d4a662479316a50311642c7527b8336151293cc49d130905b636f86a502da30743c04381832a0e02862c9430a81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29212fc25f083145a613a837aa2a707f4b31513fa38a543cbac50dd84b6106286dce8d1cf61374741505ba5fa416a866c2d705a20b5232ac7770ca941b619e832b139541a601e8760a0cf433490d90908cd304d409e80f106f6419c3349383026a19ec33495391f15419e09a8f8320a754e415f8ca69ffb437490a4fb3aec60ce46604f97aec6301cb454481826a1c04b4680a4822f045c1694387a7a214320dbc481036e277c1c389a49ed70fc4320848a9e574bcc92d45cb8526172a6f3ce0509e613647d945cb9e56172c7cb93270555172e6f38f970556116c226863308863cac2e5831907be4a0c658828904c60d2c1aa8ad5118a419403a8f6b17063aca7cbc45705553dc615f979c9e570aac79592828e73475c39c92449e570aac12b89031bce115c3198087101e0a247954f6b918a50dc83289f520a601d4a1696e319e6267a795d37d054e303a762c93523e1240e31982ab0b960a4c48193a68cd30afc3344adf89aa13b488245ad95be16b275dc20503013846702916909c23eda702cfbd22de136c8bd4dfb9f92466427091829bcf379ca894c0faec6303c30a4def8c2a33044af97649bcf18cc155844d08ae172c14493990c2a04d41aa976f2ec6303e60797649b2314942aa885297a308b449849ff97a227fa692c6a902a1322649882408b1707442c54c6b822a31aa62ac0131bf6169ca3e4bcb89e646325b3c0d509211486bb1852119812b56bb28cc10c2a5adca51419b8336151203fc07f22a625ce13b90648857008406a842a85570aac4b98a03810e309a4b9c2ab04c619ca1bac3a1075a0dd2467c1d123fd021604292609017470456a82b7136d1fcebb186770c290dd60f4837509991b964d489ab176626da30ad3632b75141e462938b20c90aae15585070c6618545ef82930c2a0aac37292710c0a168c30a82ab0c661b943f984a92d3a074414482a68fe749c430284a91bce1044b4e9251039a322407a93a48dcb0aac30a82650dc91d4e1549065116a1d7c2604747848e392a334c6691306149c4f44669a6de149c4bc83871301191e28c898685570a541554613854e202c15442abae8a0aaa29ac7470fe6280a179c97305a90aae30a866907562f2c30986330b820c643a995030daa1b5c36783470bf2259409a828905264bdc1e1800f0022004c0e681cf03a20aac15386470a6a10441799717087a3154263813c8a6b0f0c0e79503026a0eac200853525723b6c8d593a5057a4704159838d1375191e46784a108a2191c332869e919f14d495c800b1c72233a3a9c6150cd218cc5e585c125964bbcb4982230bc2382c20882f309420a2415492f700265bf43a99447255e1a7a3a9ce0b07560d7410193070ea61a7a55bd4d72439125e24b89e68cd34cbc5b386690c2a2f2c55b85a327b60a249be82a6956f17e41a685c1156e08fa628c2bd133119a6ba282930c2a2f2c319835716ce1b5c90386d518a2185497b800f051217042d19437055223147088c3f2d460bcc3344c899b9a0df2628c61516ce2f2c1ab86d50c660c1c9ed828923561c04078812d16e214946444669a31619a25b3cbcb0c6618549948615179618cc97785e1082210f45c785c108a2177cb4992cb0f1e34945b3897118a21a7a692c3611797099430a4b4baeca5d8c2948cc095bf06a40d58ed8814f535c0538e0494ef3b1426e8eba94e3003c97b48df9f7609ba030c061004118565e58615052649c2446d06d1501185614986148fe7268c50395e113b91d1e86d93b31e8a265470f89d48c2b5d1414a8af91796185461b8345078218cc3a387f3057a2b6c9ec8f6c8fe726cc50193b327b23caa3a3cbcb0c2a4c7c3a88c37068a0f04319862506321d1c20a841923ae11443f988df2a26148c44648df8a462d2c54047f38c661fcc14482a923811fce2918b088e8f4c7c3b68c37078218cc312874714e207f415b82bd0fe62a0456988df27b22ba23f9d6a70fe61a6453b4a718c6607f42c28875114e0af45848adf0d325bc4361474794e21d1c0f989a3132226545d982b3132e4f644c947478b0a1d1c5a5c67f11951d1e4d18747132129c64db8a07134a1d1c6f74a6994e204bc33f8a6895f3125420c4a69872e3e7230acbcb0c2a0d445348418919f233c4bd4a698f160f0c0e7862d0c620eac20a8d912446352414493908c2b185409a8a690c661a2457c888d1a4a5bc409389b495f304d45348615051218cc344862d0c620d745a58af90bea44fa5a5c415169638449288b739f2e44347e782e321092d2e8c38b728c2b2f2c09a8a6906863dac31686310c660eac20a841907ea0fdc21e894b0d5213041448257042a34546e9906508fa185434482d316963dc45d895bf14d93dc63448f711ffa2a8429390da8cd7231433590649d673edc7598ca68c2b470c30a506591ce0a9a7b5c6330d12299420a841909424c5c1448b739db62d2a563cf6b1f2243fc173906495432dcc563838d154122365d8888d057a268a71dc24904aa399a6f7c1f30b0922366f78e3b04aa2232692cb09160a156454049ff940a153c4ff4bb19a4a155c2ad8bb096972d2c7cbcf9705de0b9c8334f979ede0b947ca4f71a0d2049c7cb82e51ee14ede50193b3940a27445d989daa1b725fc4c689811766263a834c12705de0b9c8344f2b8566270a759cf2b01ca3aca79fc7790d85) (q (ReplayFast.packedGroup 6 0x39e2610c2571931306637a8cce981f0bac16e907497371acc26641d58b3a075237fc6ff17352e762ab88e09737502ca4c4b83ae6a2aaa5b3c2e7222d2d765cd8b5d228a16ec8a14b5d8b6a16dc8a34b45968a3ea2343d14125121a1a5a2c2ef228d01ceafd807281f7569407d40bb817603ea4e6c69913992d0e0f68d9295972b2c15b89aa95ab439483182e71f192a6601d821a940741040488f1e92b3511c4ac49ff845650da24bc497093a471a4c2cc19198925ae4f68b9c92973514156491782f619ca3eed543141d1d4e4ab94850f1607448f98d8a8e2f19d44fa426184c20c7c54c8b5d168a57845af470fa25e1d5c93d46318ad215b42b78b908bd31d7c8f9458b9d924d9c583454580f225aa221c6d5265110d648b9716826f0a4c31981368117005449e808a836f258c1204137886a18c40db8137010e110c344967526160a248f94443810e0614344860507c64a4c942828906fe51ec9888cad2dfd04de21a81370f02110c0db87170c620ca42a2974b0b920a2414a845717c631345da8921089a198c9448c7907aa04d49a482151a0a096407a858b1c0a33cc4cd8a3d130a2fec24b4137836e1c5c30286310a8a10d42e48289042a18b42f481370032043c6a4870f023a0aa2387cbb50c0a1c3a2f4c4350c6206dc2a28717051208546268663176a36dc9a486052e96341412c822d023a4b2c2f48c888e2f1a2421a4545886a18c40db8545088617243128289052a085422b862d089a1a2462689212f460ca433192891c9a2d0a2a2c435189a198c0db86890c0a2f8c2e48921176a18c4144854501de3ff4aa5870f84b247322a2cc4d25121a245f185c912420f54194862516850b4600e82d1050506de1448435189a4a243318db70c6252e414a85c924ba4a0c0c2870f16d61a245da934901ea06dc51d8b5501de3ff40eb8b75082212a407a854517061f7488341b7836e3e4c846470f886a172410d800f250652e414486310c4a2ed411e894b0cc6486c94485a30ce20ca493a9329063a573c57c8adb111a232c4054631886a0aac3448ac106960d441aa8457089a5e8c2e48bb50daa0f7c5f183190512376c12b84170ea62b522e0c76f0e1d10d631984348b5b2efc119942289870de46d08c20836f424486881b68903170474c4435890210d494144818b5a120415584350c6249745018184886b16b4318862d090230dc04385cb042a0a2414a84350886115c226880f030a4c2c94280a924aa04e4282811506f24e2429f80f519e606ec4ff9106886b0a5414482150b5a120461b85cb010e18c43168185250a2d9c20c8411086a096c2fe87530986203c60744c3888e1c5c98c85650a8a130c09c4b678b5a120461b85cb010e061410a84510272045434f45c181ca3c422d6c5c10b5a2b0694182aa8b8316b41a885ca8b5b18cc56083291bde38a436f85c125060a249ad818516cd162e2d6858b1d6537be714951295830ca422884570c5a18c436f86051bde0a242fc935b0dba10442d1813d116a0aa456091fa9bdf1b7c30292fe96872b546f78b430c293fee61f84109f97443488084e11f2916be2d7858a9f5f29fc2928a088a8b111c2a28564970710f463c8b829f43148c28c8aba96c72a9c1c58b6296e32dc429285089c53181436f4b438a120e341c9831f1685036606c93e8832f065c7144f978f12259a70dc3ab1f41384e1cd8e1a9ba70214ba247058ede1c12051c17b01451ace3a786b29b7b16846e949538f16254a657d4b5195d351e1488ffa976300e43b04769804a1da2562d6871b792b0689b95fe94d3148c7d749038f06384a388c3930e2123461d58d4681730c6405c4669933650b44fa458b95822b12240c58b0ce618c4240845508b6097a240c2890b164a0c1558481077a07341df874d06fe162c3398b6b0c664682240c4810b17419c22183df08b611343348633051204d42c5932511a209941318417120629941f78bb1133627cc293852314d1240e09a8e39194e3f2c3298fb491a318cc14485cd077a2dac93081cd039e0744054913f0c5a4c0446882331295162e8338135051218cc22d844d0cd2240c9d391ab269238147cb858b279d419e95c85cd0cd218b414482ab026a0ef41df8b6b039e1d3c96b9223105a419a96bcffd2602552cb94825b04664732965d3ff04d110ae250842aa57319a4319828916cf04d49c793a4886b170421a442b96ce10aa76ec26504c61062334c5cd08ba115c22884470c6618b41558289042a19a41df83bd0e9e073c76e8b6b24c2062489fd2231f2d3b7676e972921b93e5e89f899b13ea2584a564669851204d422b82ab1f2e46ac3344edd9dba4c025b3c3f316cd2dae1df8b6b077949861df83bd0ea25292922ca1f0b0948169ec895a922f075c0ef891693374ddc24e899b26ed0b5e16b92d705a916b62d692049c0b1fec65387c31ef12ec65638eb327022ec433d8e04a343256c4058677234242647468f0b072e0e340728996a44711e415b95d49c9b3b74189416182c2058c7264819869e2062240c3610901287e0fc8a1ea43b0b5c16a811b2551486e2d386ab2d71481e49691f2a3870adc4eb4c2d80fa30b28d5cdfd2e96474a8c6c74f26e92d6628b8b589f2f3ecc7cb4055881e106402a92e2949b2934575838b1505124e2008492890337f42405183a5d2088c462516f8cea) (ReplayFast.packedGroup 6 0x2a6a1bac5a3042e040c22c8375026a114c2d18087095a168a300cd4f124112b620c860500ee1a249f38caa86eb168c6c58449042e11641438295052204d42298375095a099459d44ada38a12b46078651214912b6846906305c243921bac1350b4612b41aa8374895b5d8c33d9575095a4414268910c895b5d8c33d81b916b619447dd917686eb1b7410586df0c4624f4337860082074224081829106ea1d741d683b107560a546a2861501ea19fc6ac4375820607940e984ad26bd040e148810283b728cc04197652ee21474bb141038206362c844875d0eaa076c224845d0e62576a081c0ab02062fbc844875d075a1d541d783b107560a4439980c129465d9430a87670ab20dd45518867132d1d9e70e8d0b05ca35321bac3b1075615647b8410386ea1d9c0f281d3089e040a3b3c3b10756168c1bad0c3211207843ae876703ca1d540e987630756113c8ff8c63010611148f88def15460dd46ac89611a81318e8618c63075e0eac1ad50c398c6424e1aa813498c7422463190930eaa074c2279280a127424c043851383c21d8c1378a6507fe144a849c007043a09a40f0875503a61d8c227826f23fe061c9648a64a113030499d908904ca4d440f081d30ec600e41378187298e144430283b107561482845c3af07620eac5978d16a113030414a8287075e4724843c007210e0a74674864f19c9421e1d783ab0762528c84082c51a22193c6865081875a0ec41d591bb162d09ce1398e20a0ff433c84c90930e0e425a49dc27705421d7c10a893a972b0eb40e681d920d108ce1198b948993256426450778cbe33da83ad4b9030941be242840ea0c311047c94131822204c263ccc791fcd40c6042932e9fcb06641be4f7783324aa2138c009008609c414d823c9dfb114c94c4ecda7ae21ea73bd0811c23094c1288e9a94d729ac2864c1bae0e5d8a5ecc45105311fae35392488fd303fc09b45cb8b960a4c148828521163bf481887e91cee009407294db0f5a47b444b95610c9e3f9414d908521111fa62e5829321164d4484345cb8fd23bf414387eb2112407c12d85cb20c240c47f2829d18360a548458bd90ca241fa60dc32929362dac0d6847897b31fa477e87eb2112407c143825b0b8e41bc14a803b17b20304229873703712f662e5906124d60ba47bb47eb8fd23bf414a90c28fd31fa460d8e7726a2422406f864f026e422a3f4cc1b1cee4d4484485cb20c2094c60d8e7726a2422483785cb20c21fac5ec82591fca0ed42ec8e110fd12f6660d8e7720de172c8308673010a0ed4a4d89ac8fd7306c73b906f0012000405987af0f6a1fac4118bd925064d6c83a85b307b52f669a890890b96418412c8fe517b21fa6818864f0512422a3c6c3b504a201145ec829d1c221e343f44c1b8b96418476682892116039483b90750b7a193c84491071fca31dc60d8f76a20f3b34144908b20ee41d42e5906104a20394ae1507781ca009483785cb20c24a0c327908904b63f9488387a70f6202d4a6c81ab20ed441e022825129cd3b3601280ab20de40c407294db0f5e1fac883907505324a0c2e5906117b23f9412d90890ca63b32883d031004a0394a6d87b510461ebc3f5906f0b964184ab1908904a20ed45ec82c11fca0a6c842c25b14e329c49b94ac1948a5e022e5d08520ce39dc14a8efd01ca2b048448255220e32c46e98fe50512176402290311c220ecc2e5510785564212850cdd3026d2b06842826515814216845908527b6421a842d0851cee422c850906f05223bf4861908904ca0a14941903120ea02440728cc4a143422c850803b210e440613292f6a187193c84550a19eee421473b908b1dfa069486190750b7a21bc41187b52141430e845928304ca421e3279088a0ef41dc2209086a143039405a508584c6421448b8f77250613ac83a5067810a04da766c44d20fd0e4e1cb839314f538ee71d8ecca08b496c6964ffd88ce1284a884921a7ce1a2c490866120713fee01e94c69ec73d8cb968f8a8f7757fcae387ba9a6f34dc1998331146d3e4e24591f107fe4df2249c49323e132d6ad385292d3d04663a781188de31bc41414cab8e421c644009302981307542e88cb4924f1cdc39a81d50ba2247a0a2ccab278a302204ec09d02890c961028325124e55a266fc5a10b3a337a467d22b2932516224fcf93093d22160c8934a90cf0b1467a47fd82820c7c3fe48598d121c6c5cd449f894e0fbc24f88cf0921070634b86e90966523442c885b10ce22140e093429f27129c1f787510ebe57f27b4c08326fe19cc07f4103810619cc0814f218efa1ddc5824f1b9ff61062788c3110cc616c2764c619252d3ace49f8cce94df29bc6fe48478bb6211a751d1cf2142430c26890c69d331d447b44cb9873e32e263dc2c52a6e31eca4a4e4d830a081498a45e9a41614442f48cac973319d4b4f961e8e1b1c34314409d97320274790431786b61d3c18b4e11aa320a7492f87d89c0b116c22c87369bdf116caf24b8395522e0a2f2c5e52b71379e6f38e108217042c1e547958126024482243cb8796011c3ca4847853a01344234a5b87960a740268a5a9b6f564c2fb4b599712148c5ac4da18ea21d64398408381065d126c9c7410d81362e08a91ac9a8b1e14398409d813a3c6a184c3090dbd33162de8a589933134c7514c898bf2541c2cb4c79808a))) (q (ReplayFast.packedGroup 6 0x46ca69fc4f5046d348e11b9101001e099480f85e303ba348c77d82e724723d22691c2650b8e4f6c9419101001e08dc16d937301ca0a6c6b684eb20a234fc6ec423784ca4404007928327b6171c7d48d451eae0b6c9b98d59046e3f342748d2301fd3566880800f04ca4f6c6a28f5726e60a6c80f8ee325063ea49a88e571ebe03946b64d45a6a24f6c72b804504ca407c77192830b8e03946a24d4184ca407c9ed9351025e395c77180e51a8124462e382650daa24426a0d3db025e099494193511cae171c6a08f57008a35161238fa92b0216fc07f86d50d9215ea6a0c2650b8e4f6c9419101001e04bc6a08f9b1a8a3d7c16d81dd26e63dd411b857b0cc2353617280fe9a8b099480f8d4104d60a626a0c265203e4f6c0978ee325063ea49a88e572202003c1428f5f01ca35b414d829d26e63d5a655c0e501d63cba488d32912222e3c6554d3f846e348e330857a8bd717ac8c34d139c4a0e744ba4bb792ea1c8438c8dca91330e9c34c957a90a3093c5db41a98c1a024c42893c5113102b605681a9034a3d0a056cf15034e4442006c0ad00ca00324cec997133e268c4d091a71339342e7ae92d8998f091cb8848c39ffa11a2433c867118613cc26d9188992f1284a374c639a3a348c41684f12331308612a846c8e173b8c7cd80ff1fa61cdc385975c8aa326942a88a00981f097c2e3841898170fd420a4bed85f60be418c940e97631cec6c943e9808e0fa24f6c5b1123e27b439a4b5b8eb21124b7d9550968745bc3964b3b8e121cb2112d1e704491ace3af86b295cb16ac6de4ad997ba331a442c551110907e62aa81f895530d2c339439b87362fb2551c1f3168508e611f85a70b3a481c11c4a9b83fe15e450b808322a529f61c1938e94ef0e5c90640a382f2028a52cc3ad1dad0dde2e78d128237046c1bb46b38ec61aca524d59514ed108e2d384228317062c6d643d18ac65b520b3c16701ca23320fcc1f90a4a0f42516cadb0a3a2b645808bb315c924a653e86c0917f07b40f781f113050e4e1c98af707222a0a445c5a305560ef2433c8c31bf51fa6949811d0c451e3666f935a81ff42847ed89290b8e1fa412180ff15323b9207fc78d1cb21fa41288f8b0486091c7ac8a710536171c97486d70bc63f3c07f8fab21423f6c2de8c9701ca29646b680931ec23ec496a82a10cca594a3f4c78d1cb203fc7d590a11fb616f43f48ee501ca28b23f4c86701fe3eac8508fdb0b7a0f6c40f88950fd20a1c1488fbd1ec23e74307870d08a63f52433c0ff1f5600a445f47e9a142219a236c0e50b7228b207fc0ff01621fa207fc7e90f1a101c7de846d01fe116c433446d8fd2101c7de878d1cb203ac7e78f8b02c60614445897b08da219a445c7e90082222a3f4c7e9117f180472c43e98126009407383e92b5d1fa67ec87e91dca116c45f4a3380c65d123f4cfd90156193c7ed844d00c61fa2516d39f2b01222e12192f68c0318047d58a2d1fb611344458fbc945b1e34494c64f1fb118063c68fd90c0222fe3278fda8c03222c7de878d1fb216e41448293052a3d847ce8ee501224af40d5860091171e343298fd88f1b10347de878d10cf19447ed478d84ce309a300c4511fa911b614a828904b60a4c7728f611eb23e7407280910f190bce91582f3272a44f2211c6a91a7d0fa64128793008e11b421183e88a97077c1898d5a8617152c4d2405794920ce4516401f80ae0a4400f8c370269007e00f80570616098c12b93db042e0a1c14a8291007230849cc88c50552567406b86610b4e219c22c81350c024732433ce990e67424c344447f8b7a0312185c0bd0616015c00f8135050e085c14a8291007207440bb82a723e624bc12d822d0ebe1d6431f811d0042141408a93890cde1a2474c845908923bf2185c057026a021c01c893680b312747a24057826a040c01c873327b6497448b8179250616745d8886700b224a402b830b022a4a3c8e640598e66219c0818179176249742ce9283122e4f6c1438291225a105423f805890cf040c3998179176249742ce93db26760a1c1488d5b10ce184c45f82a890cf1ccc01c810302f24f6c48b9283176211fc6934733ad9a00e497b933b0dbe1cca3b3c2dd05d6172a399c29129360a1c14a8039003e02943b38733267619ec88c864f222d1d9e26180d71d991cce148949b003e4cec14382950e660aa46d080f48e670a44a4d933b052a462c54c81190b3a4954a404375969a1ee204bc35b06c2095c8ec401fad9a168c10b8287052a0a441ba801f012e1d9c12d87331116219ca688ea291173ecc9788c1a8e6711144458fb30e66306a445c44f088a168c03b81030072219c68983fd017a49dc49093ad1116122cbb290b70aae266a3b3c097003e0dd42d18217050e0a541488767088a04d42d187331836219c043925503aa5aa2433c73720fe18523b3c01f0b46085c1438295026a021c1348419082a10fc65687339b0a4e3204bc01f0b4604d49888096895b4f1c74c8576862f3dc44cc4097810e18141f18cad1815007e1ba801f2eca025c9668134812f168c12b84a90b125dbc18b401f820600e409a81790ec215e42d1803905220a541ba8097026a0d24a5183552ec6099414381d906f2085c0558123095a1cdc33889210d1604e47dd9771032e22048b98aa9092a007a256c61503722ecc8dc91bd2bce) (q (ReplayFast.packedGroup 6 0x112c2d88041082e0fd41f88095026a05e46934095846e4a0c6e98181009209d413d8285012a174c6fb80411f72068c0f48c0706aa076a0f4cf3d1d861fe488541a39f72301c48c8eba8343301c7e641818ba6012c0248285250620740c08e1324e20d0c0d084411b5d068691592a083031a240b2869a8167463481c404ba50602cc025811b869e04d2025c0b30236012a092cec7222204947a141759e7a3b0c885812581ca1f0a08dc80f0269012e05992832126012414280b3023609f42e9878f00961d5c3af86af15b2025e5ca837c809702cc024804b012a08dc13a83ad0ba637dc0208b95012e05e42b98d270942119424284168237010469e8b95256502ce025804904ea09ec1428095075a174c6fb804101661bd41cd93c71d321cd439b8d070f0a1b2408d903903b63b0a08dc0ad2072046c17b81748237076c7e640b3812a012414280ad009609ec2e98df72506010418c80b3023619c43c09499024902b60568f9b1dc606ac7e94125824a3e6c7718fd301ca0c2c0d087c2824b05d407289a5133e1ba40c0897902be1c448cb81251331068693889a08303269461b891903021f0c4cc81eb074505d679b84db1e85046e0ba80ad023505d677180e50e15046e08d911109e6446208dc2ef1e92468c08d80e509621f0ca4c8125a4e21e4208dcf4901ca1f0c1a182e30b9648ac8c940b380920a142e98df71d3a395c76384db1d7a1e04ab7404b8ba637dc04a932e809302542e98df7265e025414c839d07320e0c65880410ba6141c1b18df7063201240918609023602cc7638e6b26ae38f475e804b024a03a475784391d6d02ce04a82990092046c1ce8399070632c402085d30a0e08dc18c80b2824b184494391e9178102ce1b180b320563bc47ef802501ca328c30890130872194c80d40b382460d8c0598f471dea0da414e87d900961f8c655928708723c92059c60902460394025829d20aa02cc3f8411b996201042e98507075a04d4225844102f234f409c8d271ed60e02059c547293215442a982b513c9012e4c989bd138e57e440988150fea1f1c17882c31b0210744e04049812a32c402085d30a0e0d8c6fb82370236012472b8f5f1eae3b8c14e836923ce09b2024c09505320e741cc8cb10082174c28383632506090c6fb831901662fe45fa8e6b1cca4d5c71e85d904da024401587e50fc21ecc3eb82270092012c09280e91d6e112c05b81a71d8d04964c989bd138e068c0d08d1f2bf102ce04a8299073a32c40598ef51fbe049482584d520a10496072928304861e0482c80a120a102ce04a8cb106c64a0c12181251de2039405990110ca60fec80d40b381222b0401380b2824b0a741b487d90fc609b49438f250872194c797411b9fae3b2c81590571e8e009c02280e5041e0a74048899311a609b409293fc812b174c6fb8cb12506010411b8291050e141c0f4811b1fae3b2c88a902b20ae009c022820f018211148b38175079a025461783430f9a1f94915918f0f3507a600f80832741046e65885d31bee0a1c148928300820304222811b103a0d0c3e692710d0e48ac70980bd08b2113c0be86691ed60364010819927164bea0bed04922b258048bc852f22d9046e283844506c6046c0bac1b925524bd40e681d91c0a185c70b411b9d3a40f480090f307ae0da2085d4b700263892084ca99053102be060801e8143011435b9781255a2142027c285046e450c820804f1d52098c6ed9147122e3ea4029911f22761adc050900b04920a743ea94f28143376c8a382630f1a042a027c2911e3e00948208211140608dc8a180af2016095c12a80e5009e4c84ae38307223e41cc1e58109021a3ea434e9132809f08dc8a180af2016095412b82911e3e039401280632082013c08d81751f52308c050417584ae08dc8a1925d26764e5c89d962d0d6e5d144da411ba3e604bc7d4803d24ba239c9cb81152266134c89d40af85223c7c11b9143049e0114012904101ca55c41b4404f846e450c027825704c6402c75480af05223c7a057c285015d042e1739072815f009407280ab2082280c1b49583015d013e11b914305223c7c0278fa924ba0a1448b859d0b664e5c8208a031d5209540728025015e1eb43d791ed23c61e5c3d28369201644ec35b97810bee1664138404f809e41cc0858ddb05ce451a085c2851d520a4478f802b046e280c07280af0f5e1e948a1825501434eac89d404f85223c7c0158221046e450c14290411406042c01a8df70f1a19cc02985a1201605d40be911f0236176412481e914b6211c027810722460284010410b842200ac8a18ea904aa039405787ad23c60da48058bc524a244cc085911e846f0994941823709be110c8a384ed2275110e132928309be1bc4221822112211bc6132928309be088411b8d412202004c9ed90e3130a25d44b886f0930b2d14871497584ca407c14c46f185c641ca26fd3510de208dc2e389750daa137a4bad3510de208dc27a8ece92e32edc712897504ea3512489c2e31ce9137e26f868b0cc23af2378c2371a46244c37884eb21060b9c8cf46f1a7b609949a889850de22f7c488c7230e36372a378c6d504ca4f6c9a889852202004480f829912221a2474c93c712e249cc65c869b0de1244e9ed826526a2261411b8d412202004c69f84eb233e2edc71289751a263a644898d458736) (ReplayFast.packedGroup 6 0x40e04a92830ba6001c10e81e103a61d8c1f186c90d12533428893712045037e22b8094815b02549418243075e0ec41d58dd308b2110422580ad01be2ff4205820f010e2cbc69a40df87620eac04a92830cf65d8c30294be815b02b46238651185502b600380450eba1d541d883ab004a0394bc087a70f623054a6d809319b23714142867f0e62185204ac0950be205fc055828717de0a54843817f012a17c40568295041e001c1248221075e0eac06f808306b61ad4092864f17ed02b60bf80ab02062fbc143809505220a54056822482ff08440d0808502fd08963278d5482ff0ec40bf8289012a08441d783ab044a0ec41d585a30422021c0d042278d323cfa108c0950be2083c0bf8095000e092411085b9051208446238c6d17ed0846327809482ff05fc0d0808502fe08441d581a1012a0ebc1d88087026e089659794f484230ec41d585a2834302542f88007043a0ec41d582691af6168a0bfc0950be2083c6bd817f0c9e04dc674417f812a17c410781a1052605fa107c2631bb6530a0d0c095000e0a742ec82210b720f241d683af07620eac6bd908129460b140d08bb917ee2f0c66b921e834302542f88221000e55cc0728bef210d05fe155829882eb0e2c4eb40ad844a315c1718cc8812b08840568175012a33941438c41005a0a247108273186a02b40ba8095075a354c1d580f4812b05fc1438095041d065e8e18b16812b02540cb83b10756168c133930f026905fe668817f044e0a620bfc0ab17de0304108417582fe001c14e81a102ea0ec41d5824f1916388414a8c410556069469783b51511093e04a822719220ba46984227875a0eac31980f482ff06840ba80ad03c2074c1d88d531aaa025414a81971116099c0bf908a8343040c0568bdd044e354c67a8095032e068468b4227800e02b414e810304d60a6408183ad07620eac0cb90810c6618541c4862e82eb09ac056862502ea040c14c41758c4a09ac0568227012a354c645817501562fbc1718d0c844f189413580ad02ea02ac5f7822518ce345c16f8cf4844b001c14e822518be0b8c6784225800e0ebc1d883ab076a0ba458682ff18b505d614c80ad82ea02b4148820f832e083a108c09519920684666420f812a07840e983af07620eac2d1826702fe3304597812d18bd068600383af07620eac17f94a2812b099404a40ad815a05d20c0c2252ac102b6081819717ba08841e48007075e0ec41d5829327b64d4414294a3034202b40c082ff063633245e1829d01ca26f20c0c00719e233340c08bc68343001c6088c0c832f02146bd4181858e1da20becc1b0106474a0bac22102ea001c1d683ab05260a147108ce50b7a1eda0bac291188105468e9808328d1049602280290b7217646db40ad800e336c688409583c2074c1d783ab27b64d44a5d40738bc64aaa024d2830486174c6fb8cb1008208dc04a81810b4e16ac331865d0cbe198409286811ba605f40248135027205440bc815906924b4c0cb8175050a0b4414d8073037602b40728ec7099e3af20bac01d0532421c39188590ae205d49ce8437053601cc056879503d239ac7638ebd0a5e3aba056cf37099e3d0a039d19b1d86409c79e80e500e501260c081251ba61a0404a865f2f22197433185ab1962174c020804906b634b47e88dd5039e077c9b88a652cfe0682024c17d250606040928dd30d02198432f865d0cc602540248cb1008208dc1a4928f015a0a143918d05210e01dc5cd40ad8cc2197494792d30d02197cbc8867106323a6414c80ad0422007413b842b13364eb410742118b5624641418949055a07647fc417d830204946e98681012a197cbc886610cba198c658804105220a1c00f8445089e02f439a8e9902fa3f4493b835b1f26266c24b812f07223e6a092cdd325061a241aa8135024905d6250848708c904969418689044e084404a80490ba637dc3ba817501ea04942738f9a844f56149414211a5060a44108881d0d1108461488049046e113c07a91b721f906062e9868d046e08446e98181012a01242e98df719624a0c345841706961b4c64d873505220a1423288c5210e179468342119ba602540c097910ba632c4941804106321254345844f08720fec99a83550da604d439a8285118a10d40d084b50efe0afc6538d00841f5d94bb18a9b0ef2161425188752ee2229c9058c8e8303374c3ac8cb1046e1d5c2e98cf7123e17bc379871b012a0124941868b266a1ab41f883fb06a246440c08287088a05f424b899b07222b3a0c0c29908ca4304a6b4095812a1c6483b40959ba64a0c22584590ba637dc11b818114be1a2c14c841706a20d5409a80950762301c64840958d16483c04a41e99a86068e5228c148303198433180411ba64a0c2258459196208dc0c0829924fe0d441aa81351a0a301c7dc41818ba637dc11b844b082e01046e99283009232c414281a30d1206042b183ab0762237a0d1cdd32506112c22c80490ba637dc1a883550d0203d409a8cf3194e3e6a0c0c65d0cc6169c6e984590d121c842b18561099a01dc13b943715ca0fe492a8181034632ac4898cf2834706ec8ee899c8303395c7718fcd01ca06ea04ac68b2b82341a025c6f90dea33da024c5d3009209f40c086f904ea0a142d382d1009609ec020844b0272557c04a4181846e174c6fb804904fa09d402583ad1ba6)))) (q (q (ReplayFast.packedGroup 6 0xf9c3c9881b105220d447680252966371c932870a8e3b100471347118ade15b4bc4470b8872362237cc44f1b111bc651d8b551bf91b0e2de939f2e211ae60028adf1f95151600780170a8905d60ba89988d0f021c20b44bf804212fc6424669871643ba332c74f0ebe16122f7ca9b1191001e9e385ef000d0fa685f90b307d242b226cc4d910ce3f0407f44d990ce37ec07f84d91f7d195e09a80048c5f04a40024007800e27b2310c007196512b600384ac813f001c04f461d800e302230cc00714d50c9600383248c2f001c7644611800e4c6a305c00720d118060038c88822f001c08b45d9800e25aa2d9c00719c516660038d268b2f001c4a0458f800e27e22c2c0071f490dde0038376855f001c1574577800e4b822bac0071afd15ce00392c480b7001c02d4571800e18622a8c0070c3914c60038bc88a5f001c95840a3800e028a28ac0070e39144e0038d028a0f001c68344df800e32fa040c007010113360038530890f001c55c4485800e2892221c007129910d6003886c8857001c332441d800e20021f8c0070ec10f5e003875a8797001c2cb43c9800e15da1dac0070ae90ec60038570875f001c26643ad810a4b921d5c007054225521d4c007258d0e8e16f85ca844313c41104389825e0de633d80fe81bb001c630801d01b90db61c5800486d304bc002433fa43a4bd2185c0112a4905860b08eb085ef3a2c1238ff285e309441228e4085970b8c6a642ab80220aaa164c33f2e3d0b1e12b8217042a078215ac38b2b2d0ac6003809f1c050aae00e897284e72f444a442718ab20ea2137c2851ced03a60948559072e059c5f480e91b3d09b61a18bcc844b004c165912e843f001c7174195832a03d20e5c0351a79060610f8ec4809f090c0c0804f0396245c112826d04de09c46f2916084e30604b8581ca84df090c9418fa684db089412181810396245c02783d92272093e27484eb01fd092617e922a844b072c6ed81808397090c9418181009e090c61381cb21a6091481541cb8486060461394b916ba072c0278225048a4024777902d005a0f6c40d882323da1ed412482851fba558415894da84930bac7ff42258486060461394b916ba072c02786730106428c7f88f0721aa00b41ed881b103e47b444a8897206a0a14562949b0e121cb4ab590bb0e6e10ec85841cb8302013c12186730106007c0e582451f0e0a4456294b903bb0bbc86a41cb809e090c0c086731fe259cc041801f1eaa13ac804404f84860604339808304a6092402781cb03ba3b9c00f8f4b250613ac7f441dd8302090c48b82490396013c6ed81dd1de613b476841dd83ba090c0c08ddb122e0a44124864f205e40041778f568397092412181810396245c6ed9283135e3d4c27a91608397077412482530395013e02780ab0492094c1218181049e08941368ddb25063bb413781a51e9e13a407f426f9fee13ac002426d9fce06947a5424f83ba09241298243030219cc0bd81ca844b090c0c08673057a020c15d85f518a2540c4d141dd8486309c0c0404f85260924129804f0397193c7f9404f8302090ca5c92830396193c02741cb84864a0c48b82492612180427590288303060412181cb04aa091c0ee8f55267638ec274902483bb13ac81241cb8302072c0ee8e5509d63b020eec243267638ec2748ec08397060412182490396390499d8e3b09d2398a0e5c4eb1cc50606121818104aa091c94190088303090c0c08249250639820c0c24325063a9a0adc27b004102d612b8cdf0435023e05a808f050a056c86c408fa07e426c99d8243011e436414882931e3244a406693c104ce400c7508045053a060417e82ff239241c20adc0b5011f599404740b59dba4cea047d07105ba426a002d0a11f3600143288f90800b00147c6808f080e3e62047d0a10c9e3e6a036c5bd0fbe1fba002d0a11f360014036408d8b620a0c37c82d0800b00149a88e48800b42847cd800500db193c7cc40058b8e00a48508f9b0b7a3194634886f1036208c40f81050f561ed444a824f1daa039460a8005016a5364a6d82250012023c0468f8f1eb63d34b88806d0c42096c2f1825103da16c47bc865723fa440400782db03ba145417e8f6505923e540ad879f26621f2c0e587f510122fb41b6860b115d093e01d910121423e6c2de886f10461eac014824f1e9a091c022807119ba3de2127c25b203d08960228cc6844313bc07f421d84b64ba2108cf69026d083e255813683cb175c64e41e184ea141a0e9c55d101d068613e827b2329065613a837903b23b320bfc45317b1034e13a80d306fe065410a8021024b08b4832410384ea09f4b2d40fb825e282206fc6b901fd02b628d8baa812b22fc90087dc800f037c00394cd06aa020c1d883ab0eaa1f9c46f4007812a001c205820f0ec61d5437080ad01f610243aa81d307620eac2c78b4b04dd03ee042800781be0254003821d03ca074c081826901f60ebc1d5835b03a60ec466081252eca12a4b4e41258a4a09ba081c0df015a1d540e983b1075609bc2c686051b51037e1d883ab0b46020c06086731af502b62a380950eaa074c3b180df250602b46e9844b024a040c20586e1010e47fc289412587620eac3aa81d3024a0d5413791ff19821494bb2412586320ebc1d583b1294619c43aa835b2ec61f9c3bb86992eca3eec3618a9b1f8d) (q (ReplayFast.packedGroup 6 0x1be21e856b0ad215bc083806f0ac203643a1856f038606f439f8569094211dc26d406f80de12ac06c406f80de036426d8137088d01be145806f0c4a0fd40cd83d90ade15a42338427156a13cc42281a50356321a279c7430ade070c0de873f0ad20e7c23bd14d173d111e0cd847705150fd62b7856907ea109c22389f088ef324c0d38e1887eb01bc1ec847683370364250819b087a15bc2b48b9f0ad210f42b78743038606f439f914d1569066e03284f30cc24ad41fa819b00de0f64379890d0ac2075c23385c90e3e18ac8c685b10bb25db2279c19b07ea01bc1ec806509e6537c29e84670cbe3132279c3f5033601942b0975100ea48821fac56b0ad210f42b78107820e2e5a0cdc43d0ad2041c2b7856b172e066c1fa80d90e86070c0de873f095627c455a914d173e1bccbc88447857e2de221ec4a901b10fd621e80d8833710ec06c41078942036603780d911e616f41fa819b006e0a2c016806524ca20c440d88f11096111c47d84bb020d0056368896925be0f5c00a44478336599401b410799a623ba06cc0d9088e23ba06cc19b07ea019439385c9006e1984a60810718a614e406c8900888f01bc26888e887eb23fc03784d711de019433083f511e618ccba843f580de0f649b6419b80de13ac474410780de16e41458447106223c206cc933076901be03780d9020e31bc254856f0ad212840cd410781b201bc145856f089a10e42258107004a0fd426d81a71c324d846da44db8ade15a425484a115690fd6083843918ea5e4c41988270e220fec6394107820e10245dd4107889610245f584e717cd0366037828b120e00dc06c88ff034e01942e7856f0ad615b42b483df020e2ad455f8abb084e3c8ca06410791fe01942e797a3266a314c26d88ee81b300dc2b78569020e03640cdc12f1569036622080650b9e03641f7848b2f7e198449a40d9888203647b583df00ca173c01b856b0ada15a45d08abb033604ac3308a63126a4182083c0650aba041c24f96df11de135447441078ade15ac0978ab280df01bc483810711fe13cc474410788ae110447988f11092041c41b40b78b0e182a037c28b00de02dc03283fb007a174425583f508ef04dc23340b785160fec2018bd3004a16fc3a1856f038606f439f843b1aca024cbc9883b0f6a114405b8d83229a16d46dc43f588ee12a421d97970c6210bc1fa83f7128612fa037c0650ade15ac2b4806f11d6357c21c844b095212845cb863126ca511ca3d8b6d16a20b1467f406f80de241c2db8901194a20ac083c799007e15ac2b686091a7a04e447788fb020e33b22dbc40b11d224143888829106a5e4c478844111fe13ce30484cf11dd01be03784f289df1c442db406f89de01bc2dbc40d17a501be0328025008e1c4441787ab01ca545403744f389de35f46528829106a5e4c6b2843d0c9e360a277c44d0872101c20484e9105220d4bc98dbb0c9e3702274cca50e222fc2145c8f50516307c2268c4908720fec2038c29184a310c2748848851713bc1458135180913be61c84ef09c630f2277cc3909de217c41284f309a230ca279c28b180a23d403286611b3a30a44248451189113be032828b180a056461c856d0ad214ac26886b518662ccca6044bb8cb6043425d44dd8cc25d421f6c83510910a2e1458c3d09ce30e2145c8f50516112c60f428b89d630e2032c4ef09ba0fb4032828b089630f42728c3889df137422783ec89bb019414585b709ba13bc60f8d7709e6007c63745cd90923592277c4dd0b6e019414584ef0df2007c61e44dd8b9a020c2db83ed00ca137460f8c6f01f203cc01c848489bb020c032828b09de137437c8c3d1be200e4a6345cd8b6e0a2cbd5828b02461be22dbc3ed00ca0a2c2298c1f09ea3014032828b09ba1a7461945ad9b1600da032c06507db0a2c1f688e889d35e6441943ed87da23bc34e84ed006d0fb626988e886cb15bc2b683ec80cb0d9403285ad1b063834274828a8b5b0d9414583fb080e368c7118e0d194a175c2db86b70f2622246d285f680cb0a2c2d683fb080e10242e684d309ca01942258df08b9b193c70340658ade139431685cd00ca52cc41a88608c5b15bc5eb8bf117d6329422088292a3a2f6a032c4e509da16ec2b7856d0ad200942e694b31b7248244198675104e14ac03283e718e600fc2dd856f0ada15a46dc86750a560564a6345cd889610e46da45ad851615bc2b685ad081a10043168d7317a6357c02383e7105220d4a5985cd1ac918b62d68401051618b42748d948c5b00b4932881b0f260a2c2d6840d0e2213a45f345ad8c9e16b46be45cd89ca10ec6bb45bf87f610046be45ad851616fc418828b09d216b421d8db08b5b13a4bd443658e160d94226821086cb0a2c1b2890708a20a2c1b28d7709ca35ca1b2c4e909de38041b28451051223da1b2c36505261144450436589ba13d42e6838304d615bc2b58451006e23bc1bd862d088e23c444f8ca106ca0a7447d88fd0b5a3582385c28b08aa117422d890709de23fa37cc4ef09ea321a145c28b1c5a083c476428b91da0a2c327871c8517369c1458bff0df21e4c40d88ed08123624385964d189d1be637c88ec8e170a2c5ff88ed01ee007c07f802f10361e4c37ccca5081a389a017c02f24c90a2e2b7856d008e0f9c3c9881b05161c2c62786f911d91c2e2b7856d008e) (ReplayFast.packedGroup 6 0x110c5d740d1877e0e0c137406d8f16067c91d81d1078a0344036802304862f3409b8207092253ac1fe901f1c55081e2508022833f090c06883cb00da008c25085ff0bf204dc49f89432506407c230846881a3008c250806d0046090c09b864501a24a0c80f846281a31794a818673267d01b601182432a0619cc06882072b15008e14b82432a0619cc3c5819f25ee004c10f8a7122be199c011823705ee09141288e648047090c53892ff250613a4011934109ae39cc73d86d505ce3aaa011c24314e24bdc011801125fe407c27782f11c8a38c4720806d1c8e499440d91ed112e0b2c7218373000913be1218a7125ee008c00892ff203e13d427784f31cce1b5416f8e5c89e709140368e8d1c7e499440d91ed112e0b2c7368e9f06e70dcc300406d8aa21b2c36a83a912ca39a42b8829d00da39fa277c5cb1cb61b541228e6e89d3090c53892f700224bfc2fc85ff048e0944274923f193e0f2c1da8f4b1fc20b9c7fa44e984a2091c1218a7125fe407c94184e90b7a14ac36a84f31da213bc7a8452b9dce13bc7f544f38b7a091c27a90151de613be0728a4a89d309441238fe909ae3f8c36a82e72019087e121819f0f164bfc80f92832a0619cc914821f083e1b541218673249a03fc26b9309049e091c72844db849e4d5220fd23b077e074420f421f8486067c9ec95030ce64bdc00792ff25060b6c1a391a924b6254472782511745067e12192832a0619cc027821f09b62e1c0cf44dba506540c33985d104364f64007895123524cca10fc78b26422e1c8d4890f0ba2037410f44d78e8e3d3a237c2a9050a366a14bc20f0486540c3398137246e0a5c23744d5a2f21c248bd41438286586a25dca4f063e2d1a257c7190e420eba05fc1ed067202fa242c51d2e4110f60e684ae8397060c0e58749087911de101814b1c1d117632986511e8d04ee2a0813b176a250a22ac03f1a7910861cc84468307060c339820324761d3c210890b26f5111e564895b10162ecc56544218ce6526c1cc8420830719cc101923b0ea2526c9ad82850b3a0aa468481828843080c91d87872a061a24210843fa6a24d6c95d804e88435bc4210888c887b4aec9ad4421825e03fa20fc285054d03ee09680fa87eb1b6c66586a71e710fb64a39194824f3c1409382ed1ca50f9e205977e856305dc15843e5840a30021d6c6830d0224b46a84365aaae2572126cf712bdd08861108a7b07162b82110c3912735083609483910009070634586a70696088418440dd8e561ca4331839d05b20b548fa801d0382173c06e868b0956030410641c18ba2198c1ce82d9003a1cac8fa82d50e521a2c0e0829108cd08360e0846481bb1c8c331839d05aa1c6c2e780dd0eca1a2a06ec24d0cc60e7416a85cf0e4624b449a80dd0d16022445c933504190a2e50c8333141d0936331839d05b2007439591f50b9e0a4412689352aa2101c3958464849b1c6c39180d8847b27cc1998496844318149f541c392c608f20e0c7230e361d9449c87fe8003000444c41bd800224a20d2c0010381066e0008704820f000464040e18002038207cc001110d03de000888281e71c8c38d83ae81b30ed42c2406f8a0a44ba01cd317129500de5e590de806320b468e8c6304423f22001cf2d0c9e3cba000c0370002000c20088e88003000403788eb089e357c0188c7309e203ca01bc06f052a000c703864f1c19000e00184eb000201bc01b803880cb080ca50403780ca174401b890708062f4c0e18065000613546b7866102be15b42b4883710c614ac35a868a806f000c0378459089e139c47f400380de00dc00181bc8073357c22788ea806f00e406c803681e7114c6cc40d99b1601ba01bc03700de114c06c40398006134463e403180de002601c801f010603e40798484800702bc037400180ca15b40838001001200c40018ded17c237d40d2894f2a2a31f2001c06f000623a40d285ac80070004018800309d100c6000810707c201bc032856f0ada00c40cd80f71bea323433092b5022a511c126836507ce0f9465e80430baa008411f80872ddd093600080f70006240207bc00901ee066c083856d0ad216e42eb8ca510561e4c4318889051623bc01b8ca911f21af412692a50a5623f4121815907590a2e6528003801201bc229843f000503de0cd806f11d2320c07b801e8337002403781a511d213c40cd41a589d6002600081a5120e35f41f68ca4800306941fa8001038620cc413828a800301bc1fa843f08a60004001c003001236c2001c829106a15bc2b580030b2a107a004c4e31b69000603783f5087e15bc2b5856d0e220f9c1f280090002164c1ed881b104a10842068bda87eb111c0d2806f120e23a447983f511e2112421e4447834a01bc22a845d120e23a421ec4e311fd0fd62b7856d0b7a2124001882507ce206caee43ed905220d40e1c06f08aa10fc2e68d82834b01bc0d28409081624040e18ca4834b01bc0d289050e22070e22d8445105223cc1f688f0834b113c037410780de041c0d2844f11d1069608381a51ae5041e0d2806f099e13540e183f50976041c22784531aed0fd64278835109a209c0d2806f0ade0a2c22d844f08b223cc47f8445118e23c2145c907194a13bc6be41c380de06f6637844f006d0696268806f09ae23a40cdc4531c01041e03796cd11f5036627584e3190d))) (q (ReplayFast.packedGroup 6 0x4afca0346219276501a141c5ab059a0a0a24cca65010606ec24c849b1721130e7d08ac30a2e2af223bc55d2425111e3e7935287db4edc15b905e85af00d404283ed05220a1c23b867326b60bc46f9807929364c7c2ce85a1068a1d343a882d7087e08fc15484c3088d1486327917e87db02149a883ed08ee19cc178843f00f24d6c2ce823f0cd621fc2d08df32506014c207871f24e24c7c14c874f288a1b5429093d90c42128467c46d585aa1b545b9471f88ee4a0c9a88053081e125404283ed0ce60bc421f807926b6167411f866b10fe0c640d985a11be600d414283990776111c16a846f053634143af84b1288a50cc56d86d510ba346236aca2d036519ae6f98203293648ec14283990ea20aa4223447783ca0fb413180871c520f1410b825908ee4d4404280350c9e194486a917f2446024420182850cd511de9a881e514ca193c8ce43ed87da021c1318259035a543caff83c526a2022476d840914ca1b521f6c67326b6080c1a2874908ee16841de81132689094ea03827707d907960f2871f228d07969a8873910fe435c042801f1e9200b48d28253292e4604201919f03ca455239cc5ad0e3f102c204949723011c7636f81b28e230a9c95182a88e1b0f7c2f494aa88bb2994023421184223cb479d844b1e82133c2738f350d3a3b82108c4950422117205ac0b5001e31520c0c181237d1c2e2ae816a8e0f39540728ee08c5b18b482d47058e5649fc37fcbe30ba21bf649e86e08df30ce40d943e5a50a4c2c1f246db910a1d040a146d5a2ee4674326919e89df13bc6fe45fb949217ea364c01d18d50fa678583e91d190b9636480ff000a0b947b946c98d9241ac17785ca8d930b8c5b346bda5fe013a355d45526f517de2fb83148cf319e418d833316bd1aa60be80468173520c05c80468ccf0d54714408b8f06022a320c0870bc9161e1c585868c671bf463f44f3869613ca0a1c51b028518c6012936082ab05549764125801e0492316c20f1ec517a63548ae48ae703746b54225803a089210ec5c704390b260fb82c8884716842114233869208ca2a7c3510ea506962a781a48a1f17a4287419d833a1bfa1c3c75f070d082618c8a6e837f073c0ef857280bb080c02e8186836706cc51481bf025a087a0d9c1bf161206cc582862d010626d454081ef0ee2033ca108ae8837f06cc582936b0c5906ce0df8b0904122ba43758a81031e06ca104c20915a6374c7e24209a7b218b20dfc209037e48140524209aa6a2bd40418a2917f62a020dfca8103e6155c57481bf136a082493441bf95d22a04041953514524c3457a416990ea21cc3de924702d206fc0d7462d95ea0afc6e989b48c5724b4ae5461f8eae036408c460f808e13ac1224601893a2e222fdcea519323aaa2fbd2f10d5638222f2c6050831176650c83311559173630d861f079517264d582bf15c116fe28b82bf1701022e341808a8b735bf42cc45b7a14e011a2d6cd0f1bb23ea427691468aef082c2bb92928b2b16742d386a3061115de2fd8576805300a42de87a08b27205443c87d28b1f36fc20a4587831e514209bc085026e10242058ace8b0b04743764571869a2aa22b7c035007a06122b6d33b20e915ae33180dd0d1915a60128be50acf056409a45518b9e1b222a0c5d1153114f65e686888a7317440b2452b810a4b3a0b0ceb102c24cda290c07900fa0662279c6050fd513be1e98a3a89d304d4a9c8244818303047b444ad953616a4555445b826a09121edc689033d083e17582e901fd0246530832919fa488a023d0a1219618940238e850ca25cfc20690b6808f011c048829521950246048909f0052011c2de83db103e2254143829120664244307870d0ca2431c22990b68123011c22d8047089e0242023c04721960844023820f2195011e27790c9008e42ac20080918ca242da023c09120660a14023806321a2189478184ef2192486432890b7080e427c2799711012643a415d90af09d208742f1843b065212b425490c7182e4012048c06321a23c0c27790c90c1e024427992830486096c4238fee89e73c0c662909e89df428490b44e9815640c222dc45b2195135e93c8a5c899b29941e28520899718145d24443a8324f2ca9644359bfa1fac51d4379aec6301c1bc4371875e0dc421a43d787ae133420a442b8b1e10ac5bf42979af241b414b44278a4e27ca1b9d46f156d0bde38390f880b7016c11f42f1aa0619ca14bc9b513d20c8c4e9426f8c9e435a122c26f048a3dfc14b844b1ef50a5e13782971f1209142288f7e852f09bc1228f7f052e114c7694297ad0600b413782451efe0a5c723926510461ed4072843b29b23df214bc245081a3dfa137c2451efe0a5c13784072d0909be13782979ef63e142718f8284df09142268f7e848b19447c48495052a0842119c59d0b4a08ca11dd4231bc5087e34496f1040f04d407f419f8cfe03fa0c5c12b0aae2362068c523173101b636680f30d021a0c496402380da090c0118b872352243c1cc810a8047008c121806d009e1ce4068818b073e1e2c4b183992075062e011806d009e090c8eb80d10c821e2c1e181d10922499c4b1859d0e72540c21c843b084e32bc10d925d2642159c009927d099649340c540d1848601b402780230e721e2ca818673047e08ec0078019285e19149a4918501a210e421d84271aae) (q (ReplayFast.packedGroup 6 0xb063d6912b27b63e7c80f8f19214244a417382ef20e2436405a82850a4240fa0aec0c121360b042958f190b0a3a8412880e50826426c97f815d030a25ea2c2c2c1006a4bdc61380cc8a57426c0608291003e14ac86c42c1a13651bc14d911b0486085410b857504b6099c80182ab1d420114a7987db0fb21ea43f187ed05820a1c83282a7118a0aa43c881d916b50b0678c925701ca01ac19882c08aeb449c32790a1225114ae1748f9e8a43400c123c045004a0394123889724061f920f2d15d108249a2025c40b0ba60ffc9ad8687026a102c02590a122e63ee427681e5292e14820b6c0f503c206e2025c5d31bee012c043856c8097174c85080851bee102c295804b0aea15ac0b6868917c6047407786fd0b1105b62ba85d30ad605b4025852b214202141ff8df708162f342c2811d01de16261548b2f217516166fb8bcd26b61edc2c245758ba601049ad816d009642841ff8df708160a6405e84590aea5e1c9e38c1d2cd6161653286008aeb174c9ad86891a8e20742ba416d80964cd40c485d31bee102c93b85750d1a16243829288809701041428673026e01ec0b68189266a03d40f3804b1fc905b62e9867300f60a1409b840b07fe37dc32c881d252605b40f3804101ea0664315416d8ba637dc1ff840b0cb205b429585850ce60a1440e811d026e428426f894704fa45cc5d484b48cb319cc1428df70f6e1a2453297870c0118ceb808089193518ae2ba8a5306f918069f3821702ca098c10b852b0f32011a2bac3a10f1908ee09681590b4615d430a824d0c025d8c03b8fb306f20914850835b0c56054c39e9765047629a2315c159012a0934096838b000a03cc35897710eee59ea11dd0a12eca155c11d4601849a52440b597648aeb04b41ed816b025a5d9429285551f9108ee3278fd2832f155433f964303f1054e8de81968177428436f85ff0bf21b7409e80bb047648aa05dc5b7030a38a405d896d242a1e2c51d40bb827a16dc0c286df0dba38a405d8a3b0f1615d40a7c01325ed02ee0c286df0bf2082c36e8e2923521a9c6a88b5501de152c0e78153029e02ec380872d033f04b40cf45d984ea360211dc031027a3b6c0ab8d5d0476348431945cd840a0454041946916b218042e684070d3e17ec22980e50139173683c82e122ed15cea4d8134878740843ba912b09da3e7a1b8c329020742842ff835102060422188cad505961762081c31106e215cc8508eb30bfe0d1c1a8878b0b9a25948808a99002649c41e181cd02060b4c31541038cb2040c2508b928c5703c45b982cb049e17662e582ef1ecd15ce1e0813486e31eb41944311903a4a0a145c1350ec108262b997871ad5071640282a8818b0314507831b14190316198831f152d02de14583390bb100a63d6840d0052020c0c2801f081a1eb40148185080e10042e185f1018a087499d85fd0cca011c0c2803d261651149bd80b7050a0a9c468817c816f061485094e32676020c9859285186e0a6405b90c5118502de02394692392538c24a8671016e05f4344860b171222a459a81eb1e1e0afc6cb831116d22e1416e922e818b10343d68029030a00be302933a8053103424a802f00521eb4023860500e61b442e180c51aea07148af972b078a2f341cc841f226a0c7c56441c5808e15ac10440c58c0a170c3d6804700e6086c00786cb0da20b6c0e291a90189071610d8013001e198c3158370818b1eb4302804700e60a1484285c30bf21b2c1e4821b001e0b6c2a58b5523e6075c3ac8a5280e7428430286cb0f5a0ca414c83a90cc608241d58072805f00a4302901e80531eb4023821d21421eb4200840d080e1f0c3e682fd1aea00a40e2802f1cc6031481341c5a2a23ab4062c5bd201e0312017c1c50fb61ea44108dc3005e3b0a014c7ad0f861f2c200840d080e1f3417e8d751ea639447e68fad005207123e6c2fd1aea3a9488e9007038a1f6c3d48dc31f461f2ea87945725291f0e3d6853d23a51ede34593e70cc21862323c64713190c469ae86910d2e1a641888b488d0b314c59c86848f67146c29389fa8f631bcc4fb44938c7a124a3d7c12d2de50c8e5a9832316f50f26340892d079101869458060830312840c0406180c2246409045838ef21b0497585828f5b099492547a7aeca5d8c25197708f4b1804a344057abaa127402b47a193e6266c26b8129067209123cdc99b13ea18bc26b4799a5f2474a0aecea102ba3e7a062c15d018900b68508e8b005a1944740402d880e39ec3cc8e33005a1e6c228843b1d1639fc049860d095259348f5881b0e062094212852d0ac91e6e3cd879fa1423a2a3cdc4070f3218943cb84668f3339ec057860e8f2f10e473d843b1d0e138c02347958eca33ea39ec39d27851cee6e692928b0f151c1cd43038c0a0d4458142b9831e0cc40f8839102820b1418183b70e761cf415c85868f2344846ff90028f1f03cc1d044998a3212623c6c0f5026d1dd612790208ec74b4c09a4761ade203ec07f43db8e060f6a317c3970c5d1d765518a1f1bd11d6e09a8ca704891d561ce887a8ea70e7495946fd8f161bf22b8c2b71b6512265f98c128103020424483f884bb37dc2b8859d04b91d1e17885a28e871114227848a8e7f19fc375838d28851ce6ba180e500051c7e350866e862f51143a78d86849b093418b46d5923e1e1c919466ba812) (ReplayFast.packedGroup 6 0x57635d871c816b0c8c195833d168d00ce01982b080974f9c30e400380963b6400184eb1e51012e794804b0005023e12b80b480971a742688f268007060476c80031e6213b4794400380063c640258e3703023b640ae8f29011e1eb478081851ed220e468d87a30f26478c12083ff04b63bac91294f309fa0a6c26643ff9e320fa602092f6848301041f141819e32090422a8ef9019a3c3400187ad03010e06041813484833cc47948f190c12134c793418185ba3c02001d0a100050576013804b1c6d04ee3758bd48143198c3408a5281070fa41ff80a1007e04e400e83cf0b9e073404186090276353c92a8d3d02f2080c0e892cd003e4a0c85084650c0a59d434385771ba2060434085af14a6025c07a90f92222193488740a1807e0fa41ff81391a7a173c0bc8407089a113c21c92930b2a028404b828507010286941824302f2165408e83cf0b9e0734304813b24aa00fc69e931102ee080c0e892cd02b2057412091f3125e0a1434085af01ea0284327910e87ff0fa40bc8e2925050fa61f483ff07f206121ffc61126160fe6204804a879f0f3c1f4c35525050f3e1e7840b030a00fc1f1c60525ed0f3e08e844b079e11041f180870d0e4c2c8f8869d0b2a49546a783f887c71b7c99d83cf8896012c0c2406f807a01ba1c6d1310f7d0dde5e6839f24da428414c81d123e600ec6ab8c4a84a7085410b822b04a50c46ad38873113621d445383390a520e3433b88e50c9e32d2070c1290716038207cc69901f10bde17b82cb13de0c4217bcd0b00090b061608eab1c9613b475242eba272093c6f542c1849e453a141c3b525cd094633a9474846f169c2f188c0832f14940cb41e9874203d400241a3946204a45444163873a3062087c60d094a5362086d73707060a62050cf431d8e459404981e88087010c38180cd00be4284050810f0d12010c02f80cd214202840b1810f0b9e1c0c34686630cbe4cec04b881d0219058e87c90f70d3a133c87a410f821e0bdc87f40c1822a2b7495740a1a1fa043cb32804920fa0b7462e4043819a017c0478457008603048ba845908823cbc8ac809302c602848c0416388ae43f422a804920fa0b7485e40a19e5e012c75b85d3195607a405081632036535485e40c180be023c06680c0821b1c0c07a40c18c9e010e22b80c103460434021828307fe0ff475a410d821a0ff487387092295043616090fa8087018c22b80c103461c0c01f845908aa110411b84171e5a41ec8ab8213079a024cba8869d0b4e34948b5810d0ad2010c1fc846b0c6108de0318250834745f41fe91488183115c38180c122fa102c0d182512301068e87e823705d642f2060c3e108ae068c14180c1026e102c160c70922fd0a0e381804b04a236fa0d1c3e10e06018c20b845908820a0c0d190ed0e1209448ad428380c61c0c78687091e6209463d6825083470f8403184170882116438193db034609469e0933b07c61a220d1d3db0126009403183e104a20a0c0d18d1a850743dc384917684a3423c38483e8821f31c426a40cd8526017c04780cd021e31dc8b942478e460dda087ccb1026a012c123803f2616020c304813907e223440878205050a31dc287841722c63eea123c2470b9e15ac3048c77082e04d46a79311262e0a149a48cac848f00fc36f86dd0416178c30283fd23f2493c29897570e9e1e240058d3d271907864a18c84819b023c02f825103c203340258293050a0a44304828305823ad4108917d048e411a160c04b0c9e460475b8cab01423cba141d01d09a6405a0f0c0cd0506078480c8fed05260b020f0c0cd0096105c01f85cf12ee0a0c20281e120f60f3c82e44058c1242d48b583cfa1420b06327804883c30ffc1e7810d019a0a4c142829103c201243278eb504221da4823428386320782128c05f019a42848b941e180961cba0aec3e325050336066813525fe0574bb780830c12171401f8605081634f41fe930b250a17f49a392f111a243140f08b5928d245c415f8b8283c3011c85a84cf21710576304803f0c0a102c69e813907fa49fc985934725e20ec446885cd008e42d426990be819b00fc88040c19d6e3ae4749408f9b4a017a035c283269e0b6202fc0cd00d6014c60790a1225201ac04780cd0aea178406085ff00be4614a1b93490c8a09e41d5828509be254c8958b3b21b1017e2ba80cd011e017c61f815d007a31dc15589470bd225920aec0cd00d6014c75085750582033403580531d4244947cf815f0182426c295818504a24a7c78c405f8aea17fc066808f001e0fdc02f81e122020572131c03d0a0901ae2ba806b04ca426a0aed0a1011e03342ba85e11dbe22d43a88287050a34e420f80f521b1023e2ba80cd080a3a84047909b04ca0b02047c0cd0aea101475085c70bc20304128806b0c0e168c892950302c62872035c0cd0aea10147508251214244a412d9003008a023c89290d902c60a441428f1924ae40fc07288972b4601aa047c2eb05d244ac0478f9e819b4284066841102ba030413185a30ce61d1c6f9895b2652202c33b912a84c7098c0ae80c10822021c6608c070ace3e7a131c4110826098c84d44138822104c290831908220574060881d077e0ef4911874f039e5ca2290c0870821104e14982672252193c893415d82ba428420982650199104e209923d1d41104e85080cd02ba))))) (q (q (q (ReplayFast.packedGroup 6 0x82c36e8795055111b684e84ea86cf0af415d832e86af175415f8a7a8513511c4038356849f0a249418287050a002432790e31e2a0574236801e82bb4a0c004864f21c652e40ae910b10fe093a193c01f04aa002217ac2f50d7a0bf63ee824485eb1af4027935103090b9e2ea85cd0bb6063c3bf81f1076e0b141b342e18b8e37da06fc0df048909260ed8c3714c905be132869f280e180c302824902de011c532821d05930aac46282150bd1092634f8605010e4c2c10e82a681c7038ca19855f115a11ac3f2845705ce148cb7c41f784060d3c043924281c7038c276845708d60ac41c182c91026149c0fb877b11a9038e07182e708ae148c15884570ef6157c456846b0fca583a071c2b108d60e841c1845705fa07c419388150f8e204c3fa82050fca1a64344867b025e038c6c780ff05ea092428c82c30bb20b8401e849f0b31157e23587e508ae0e0c40b855f05625c7c0f882fc8abf1f24a1982e707320bf42af85768fcb0c8422b43eb853e24ba0fdc1fb07d5001e74c80068af715eca968b608fc7525cad9404d9ba60132125cdd304951e866e987a082a7374c0a944cd9ba6133211dcdd304751e9e6e987a682db374c0b6479b9ba61e6a3d2cdd30f49015e6e980568ebb374c3ae475b9ba61d6a3f0cdd30fe50fb66e983ec847b374c11e45b99ba616e22e4cdd30b9112b66e984ac8fbf374cb1f43799ba60de2213cdd3084d1f766e990528843374c21041759ba605d204acdd301291f6e6e9899c8fb3374c5a147d79ba62b22126cdd304991f566e98b2e8e2f374c38b47d39ba62a8a3e7cdd315951f366e989cc892f374c24b47cb9ba6491202acdd300a91f0e6e992228dcb374c37247bf9ba63eca30acdd30c291ed66e98fba8a6b374c29a47b39ba628723d4cdd310151e8e6e98f6c89af374c26b46f79ba61bda3cccdd312c116666e985988f27374c9d447919ba6462a0dccdd303711e366e993ac8eeb374c50f42979ba60a5a08fcdd3023d0cee6e9833a8ed3374c4fa47619ba629da3a3cdd320091cf66e9899a8e5f374c8e0472d9ba6256a1afcdd306bd1c766e98ca68e2b374c60345a99ba616a2384cdd30e2902966e980a48b23374c2c847019ba61c02382cdd30e59168e6e985a28da3374c9c246c39ba6576235dcdd32ee11ac66e98cc08d3f374cbb246879ba65d8a336cdd32c4d19966e995d48cb3374c4f946479ba646ba318cdd3137518ae6e988dc8c3b374c46d46079ba626c2300cdd3134d176e6e989a88bab374c4c845cd9ba626b22decdd3139116266e989dc8b0b374c4ed457b9ba6275a2bbcdd313bd15d66e989d88ad3374c4d545319ba62602295cdd3138114866e989928a1f374c4dc450d9ba6271a27fcdd3137913f66e989c289e3374c4f044ed9ba6263a0ddcdd3037513ae6e989b289cf374c4e844e39ba6273a270cdd3137d137e6e9897c89ab374c4e244d19ba6262a267cdd3130d12f66e9897e8957374c4c644a59ba626da235cdd313a9115e6e98a0688a3374c4e5444d9ba62662209cdd3132d10266e98978880b374c4ca43ff9ba6268a1f5cdd313410cf66e98982865f374c4f143239ba6279a17fcdd313d10bf66e989a485cf374c50242e19ba627f2158cdd313d509266e98a008453374c4c441819ba6279209bc675097902b653380ad14e5047e3d98646821f5a0428683fb0af6193c7e1404d849a054c097836c803f043c0268e8f003e113474e401f803e01ce3278008809b3a5c26884eb1d2a1a74002401f80e6099473c825b1cbe090c0878e97023e007c74f869d08023a5474884ff05fa0bfc8e48e70803f043c255811f003e38d474b807304ca39e412d8e5f04860b847388407080242847478e911d3a59342ed804d10361e4c8f18c130452092474a411f821e001474b840709d63a3a039c11f203e38d497f800525063a3c97b8013021e10048508e911d3a593440d879300e63a7c1738e7112b204dc72f808f05da39e209bce9718263a5433692ae80e7407c3d6856d00e639e208fd01f1c6a4a0c74792f70026171c087840125d2181c1118e911cbe42842ea8e97009a3a74b26881b0f26304c1f58a3f1d29043e749865121423a72060c32f066606ca049ca8d275d021633080c08013021484a82b10012376c08f40099d36428488a8009021e4384b2688230f6a30540048137221e0ac404983fe823f21fc08f9116826f0604087c2b10896443c087800509ce4422087c2b1087243c4225910f001204dc74d802521424454072810e80133c4c1588009089e4382004c2b108a610140048004810b0214002832321c213ac8844323810a442400282b10896139c887408588120c8c19e91151d36021400f8f13004a090c15880e50826443c08790f108721b0c870410f810a007c789810f0d3a440a209c085003e3c4c158841308964382209ce9b01ca0ac42de843b149643c219ec2b1067a0ac4226818183024382204c40906474cec1919116881310248339114881309647ff8085003e3c4c121813721c20ac420180872c9a43aca87881b009a176c83591e3111d0cf6228910e85630cf4158440589e2443a19ec625159d047e19e90951bee1684201800509c2440c173906b023e256495743ff887643c2191c323067b0bb4002432385c2599483542b1a1424452042c08514663a6a0c0c4e32211) (q (ReplayFast.packedGroup 6 0x1d042f74039821e0acc01c85a324e21e8c011872d02ba1ecc294810f056e3c8409b90a10632175409e84a524da073409481410f96014443a86070fea059c002838b0f9e384c3a986712da1059e011813706ba00f47fd8ce71e6505060ae867302824a0c57c413d82ba1ecc01c85a324e204f43d1415d8072168c93880230e5a0504850810f1be61ea40ae87a3056e17541cb80092372193cb18415d8b4604dc1a281412642013a0a0c0390b4649c4011872d026e17c418c810f02ba1e8c15b8a690ba904de08782b700461cb40a08137007205742e6927129361e8c2ea8e1f0f650576159810e828304dc01c81410b225e1c3974141894a2f342e641378766168a087c10f0072168c9388137057a13f209bc10f057a043c011872d026e137c1a085f514d2148209ec0231c3e1cb209bc0230e5a168c0878039293637cc18c90a1068a1ea433b81370a42143c2fa81f3072e156434c80090b064ca43289118826f0af4087c039004606cc300810f15a2168c24e8137293637cc18c8a750f524ec41cb96310ab221e432780ba826f008c0d9810f15a2168c300849d0f660ce429495a710ea21cc3de924714ea04dc0748ba70f52039434d82b50f9d04de0878ad10c0200e401181b30b4612743d995a710ea1ef4294833903fa29d4a8780e902522e9c3d4800501ca42841c581690b0e1f3a087c03924e2168a081c73f151d02ee33b88ab11762ec495340a189561c0c09a8689033d00e601c83830b460e7c1cc87a9057a028415985208143008c39685a3056619dc3188bb30dd6063c287805b09be0d141e287bb09fa138428e850a80b71dbc09b40398142008c2d1839f073210843d48039068a1ecc094821e8073008c0d986770f9e168c1e287bb0f46026c384850a804700e42d195030f16008c3d980bb025207b402d8bcd077e0f143d483990f461dc43e7855911c61944af0405b8072168ca8180230f6602ec0948319068e1f5c02d867102060e0c1cf83990f5231ec3e741038072168ca8180230f660d1c3eb8141063202ec93896a10f45016e01c85a32a0604d4850805b0072168ca8180230f6602ec094862f000a1ea41c581630f9d02ee01c85a30046028653a8099856e175202dc0390b46540c01187b3073e067c3d4403980b64a0c04c90a1017600e43d680e11bb6174420a810302124e441d08c0b021e141c31f892d1a92075c050410f8cbe352a081c2750f5a376c1e440e18d9a1eb4850890900da1a0c49682991bee141c257827704f21054379933c8073040c01c91e12c5a043c3c18d5101c1043e01c962d23c2040c02d809907420a149c382a903b2023c529403980724a0c04c805b0206043c09e87050742067c1708701069a4a2c6e6922b14a5043e04c80bb21424a0c01c810300621b3c28a86452202004431f813d021e14dc231410f8132428401c9283027a016c88080130dae10044b78289098d040e05d803925060264850829904f2040c36b91010b8e004c0878da1199e1bbc6eb859723ed043e05d9283214200e402d829904ea1e4407841038132428405d829904ea016c8f08ccf07921e4412e804f02b902ee02d8099214202ec1c1901f0a820a1c54c91e12c5a333c1548cdf032902ee2a0803925060a440784039807a477c04c891702064cec941841500b658b4087803916ea1e0c05d82a8821f58b48f09283082a016ca1b934923ae09d46a883c882074f6c04c405ba5060264a81810f0f5a016c3ac863f020604f401e8ce70e3e2592081c10f01321eb4a81928321423fec08181670b5a194420083c28207540c7fd8099021e040c1cf87ad25061184018416780b618fc087896525060bc42088099068e4f645df810307721eb4011878b2a06428421180fb026a16b4160803101fe14ec2dd82a52656011423b845300163e8c26d958080b71e2c04c8347021e1eb436783cb02060ee49ec85f90bfe250c02d89470a5e026408792830f5a540c09a813c821f02641a3878b05e24a0c20a91d708de059c04c878b05e24a0c20a834723ae50dc01c86cd128e008ca8190a10eb2022c07d813509ba043c7dc41678046540c85080fb026a5a04a19800a80731b648f0962d0d4a00e205dc275079102661d580990e0204b422d809907561c041e9828301760cd451d8331075a1c140b38ba515e5059e2e68525093a059c53d4099883e02ec3c5923b03a204740448098883f0eac33980bb19d50f4e05d929287931e441d0824e875715b414142f5830a020c20a42e7892a51bc1af428381761b7a127c327049d082e16982d500325372070c2851acd02ee05d80e10f16107a070c0bb128e082c070875f0bba0a0c2e18f11147604d417e42838dba0386105870101760aa4156826b04ea077c1e984ef05ea08842e4835705ce038415f8ad6841715b405d86dd055a4bfc6ee4117822e0a8c24340bb87564bdc00782db01760a142e392ff0506082c38283a10abe0b349038ddd033e1c02105c0bb050a1e0c10543aba5ee003c16d80bb050a4d2497f928326a2407c5e6950327b2008c1e291a906be0b0c0f3925b226a34cc5d184a50ad217543a584ea8507170c2f186cb07920eac05d83a10e760a0c496856b251a075c21e87dd0de2091205dd0a1203e4d4494192ff05320eac05d455f8bf2157c350854b0dba47ca2afc92d240e33ec353854a8417) (ReplayFast.packedGroup 6 0x1cd49498d57038e038414382a881e71a0c062821b00161e0c09a835521424a4c39a40dd8d06031410d80150d021e0c06e871b01e604d492a835506de4c440db930b125d03ce34180c5050a0a4438d87290436160400a800b0d020704079892d038f2bec06541c18ebe1a9449e86cd0c4609a42348bcf0829031610a8022802b002c34086830f06428400a875f0eb224d449680c5023a531430b840d08bd031600580150d021a0c496887f018a032c0bfc3550045032e11d86b0818b0d441784015818a376c00a40c58f0624fc06c40158046002c85086810d060c249e38291010e04d400590a10d021a0c18486a70b2a0fe423392d50b021f7466a8245118a1f52005c0c5001600542068ddb02390056340868300161c64393872b0f06032c00a89032b8236fc1eb40cb80160314395861b02fd002e06287190f060ebc28383b50d4a002c01184a108964b2a005c68300161c643c183af127a008c3958087026a001438e8cd5056e251c6d940c58046002c393872b0c0a2b3a005c00b018a59d4011400b8ac6042406581c103f604b400586810d06031449689350a8e19c412683910716125c0e3857f10ea21c43de885b10aa20f443287fd09f212c415b8b17161a2c8c0f2952d08360f849ca8de1164e1b6c59241c78d061a04062892d0d3d032e0e0800b0d021a0c062892d126a18d42a38671021209340fd812d07220c8c24b817509fe13c43be857f2b36032c43a887108a2554c42a883d07c213e423984b108364e546f0810f821e06020e0c1c108120e44084833c83831a0434180c5125a07040e1c2b7141507061c886810d06031449681c702131604011400b8ac6070c1c8800b0d021a0c062892d038e070c1c8800b096a1a0434180c50e321c9c39587830a4a2a7c0848af303820cfc961861b12ba570430c41c7867a0adc51841c380161a0434180c5125a0932084c24303860ea408441c3925a090c3af8309009e070c0078d5680171a0434180c50ebe1cac1b8830906a2002c0e38faf0d021a0c062872b06e20224496875f06120d44b1d804e838f1cac938400b8e5649c41c580c50e560dc404486810d0624b43af830906a258ec00592c3038e013c14141c792ba5e940e3428394421494573400b818a1cac1b880890d021a0c496875f06120d44b1d804f0015031639587190a0e03143c183be818b1a0c38c8783075e1a9428387650e5603141c2839105062a7454a831b0525031638c8783075e1a9435185070eca1cac3408683050643345b180c505161c6428387830eca1a0c3958283075e1a8c34090cd0d4a2d8c06283cf076a495414491cc8527011c28b8563153d031609a84e92a720b740628f6f0716146c521428b830a0a26043856f04350a0e3b283af14b209f449e426383a216e20cac75f032909768c684c082770e3c09d4197825a065a040c1d90101092e1a584ca846b428436a421f8d6e214210cc6f50ea900b63d6802c824b004c364401980320492024d0a10091029601180a484174284bc141fb82b21d7203bc077007107b68508b9280cf021c86e400d80ce00320cac74f0c3d02361c18194803b007404641a5848610fa00ac01527d5060e01187d882d31dbc0d241678d5e3c420a3c08726322ac40a3922082bb0ba47dc414f8632094c0a081512142021c2e88185261602bc34e892f0e7238e42d5825b0b660ab43a88d8716b105060438185027b020c32041218696094a07cc3a701f1044e2d48112822f47442c24113953607ec256410f89660cba075c6c30eb500de01b8b8a81af092c198831f08a102ee11782d50b6224bc1f581d903be048426286fb18b1014e32f926280a30144143803900a209d4011811300a2050401c80bb05ce194432980eb00a6428476540bb80a2050405d803904ea043c52690a1007209d439c8acf0ce60e8406b820303060eec1a2811681774284028803904ea008c05d81138446053c16c40bb8072014413a826b092a293416180230366050409e805301762c1c089851d12b22c0205dc03900a209d424a8a4d021e008c0d9815d0b922b9c53c8559276258c443c864f0176035c18c818282bb008c0d9805104d600e413a86771e42293416186eb2ca2200c459858b0e25050601c827504d613ac2ea84a5071a15a209ec051007209d4526807d050a0142089ca8323aa2c1a06bc039007a543c28281132896246411a83450d5501f6004801f0c9e039478a405180724d241af80230366428402882990212407c2d0806f06ae1c141c9846d00e658c2037d3d90c262c6c5b540518706008cb80803926920d7c08782c300de0a9c15481d101ae1d44131805127b248ec92d96f100724f6414982912506008c16b80ff027a01f456d8a7f068a04a489a413d9a66129203ec31900724f641c18023036601f453c888d06220d1489a407da762513443a405180724d241af802303660d5c3828f1d00a101be011970100724d241af81b3011e0874037820b27b20d5c382846d169a58c433b8f1680df023c14980232e02043c01c830d046a01bc09e81d102825b8403e96f112560b5c1d0414180465c04145413d811e00e408780232e0247cc3a8813d074248ec101828a827b24ac1668219240d043e01181b30072004400e827726920d7c10d85a105b24f641ab87051e3a0e4c028c46d0ab258c433b80930c9e))) (q (ReplayFast.packedGroup 6 0x2f400585d10d1602f4024803d050a0e0c85087ad1aae174404080070ec61a742d3925503c234940058123022619c4850831900e62e0c17d87f510260432039c7ad0ce2428418c888109860bec3fb87c7036206445d64049807a02f409c866302221d4c34e85a70ba249540f087631a4a42843d68d570102001c005887f0632105402480731102130c0dd8481153e193c53485be80e72e0c07a807303560afc3ed40f58c9e0842003c39f2da61e1c32f8006817b1ccc99d4081a6761ccc005933b0ba200f485081350616599409c892103aa4f9c0bc8349069e04441d886b3123e1d4c92980810f1e5c6203ac5670d61019e58a803b856e11aa01bc91d061d00c601885d1050e00ec14880af017a019c00281b9002a00dc0e3868b0cc2198c07a8d571a0a01d207ad787009a1f7400c891901e9071e2a08030837300c401d94b70062079c14880af00ce001405e828700765d443448d470cc2207402687dd003224641aa80f5810e4b446184067806200ec1488067296e1a246a3881d01e9019e018803b296e0a441438031006e0054057806700eb01dc026806f8f0e012a033c2950522019c01880150ba21a2c3318661050e00ec057934900ea341412b825904b601bc74c84531f7242ec3ee823d029d01be8f98c030435019e00a85630f0a249a01bc0150ba2071a018c28700760a44057806f0062085c11a8037103a1f740dc800503d200640b682c70332096c665837e806f08d4148828700ce02bc11d844f08a62ebc01b837b27020a0e0428aa0847702bc1e1844508b2379c7958ac6846b02bc14a829100ce1cdc22c84530785086e03a82a90fba095c11591d3048901d6309825716d500c6057928300ce0f0c057928308a600c2037c07500720a1c14880af153216742d082130c2601bc98f87490ea25d9a109c0a50cf603fc097816986ae035615e82bb089901d603a828700760a4414a80af042e30dc06a910104ae03741548c4b02da00240b4820d8cfe19ec3c941698c9e446206ac087052230dc14380af25a2300c06a804d292606e206ac067050e0a4405791f30eb2312c1bf81e901ea035422784530419035687f82ed211d01d6333802280cf0a440339271043630dc40e8287015e01d403b8c4b26921e6a03ac29100ce49c410d8c37103a085c24a828700760a5405782350f3601d4109874307de1364532938116e501d62b2844929d63dac06a894300ea05a42d842358522019c10d821700760a54057873702325e1c11a8e130f0e116470d910104ae0d0c2d2848708560bda033c21b05220a54057823b0e6e005422c806701bb09341c4868680cf0a4414a8da1092a0a1c057934905060aa403380dc8477086c143803b052202bc05e81b9047600140f4820f058e091211dd3490fba04bc04389191d761cf20dcc1b906d2093210dc0af052a0a44143821b04760a0c0c1803900460a2c154821d292d0a2e011960d292d0a0e14883d084770a1c01c934906be0aec24b421b80724d2401192710c262dac1bb835f0ed2196438b821d011e0f6c16b85cb05c60c9a106c295052202bc1068036842702bc018420d85221cdc14380af14f9071e944868a838311ec3ef41a7883a012c00a9750827b063c5b2405f8c1e017a08bd0452415021633d82cb0b9500fe1ad91d3008d00b60168134805f135c21381b70cb100b624a933b027a00f401784952676021c09c8111061634f434e85d1015e1cf409190a10cb21a2434593e70ea62cd432e8419086e4a3c0168465034e20642a38497047a1ddc91a84b7022d00be3d6802f007e011c2b7933b245a181498588d1047900be26b8085005e1eb402384d7067219620dbc339008d00fe01f8495036e069c3208022836f00fc24a81b70c824cea0dbc5c329a206da01fc5cf007e0ff40e080830f6e069a0e0c4d7010b00bc213403f826a00fc2e784950106069c0a6868503821984a608115295615843d8842d010a30b420b41c18106173c0dbd3e70b65069e24c8658824b049494a41459e12193c783405f828a069c02f90a12149017e328805e834f00ac0a281a683534634b3541a7881a428c850864f214905161fc802a805b086c232402b838239ec1068e8125ba083474081c11cf60a2c0e382831cfe00b4122802b0c4a083474081c11cf616ec0d4801f08963a1c96d81a7028a0a14734402d838239ec1068e81036e070473d820d1d02112c7438047047618341e680af1c66083474081c11cf600b41fd96650d3a3a2473e82931cde3a0c2da85d70f3a084c32d87d08527070473d820d1d02112c30484391d0e3a0c5e08e7e8517113c7194283841a1e5c740423b89ca3a3210dc3cf24fd083685086511d1507063cf83d90382071e746802d0c9e3a220e0c1c7038209120e3c4f51cf50706338869d21b506de21c8e7e82d318f4311414380161b7a079c76f0d2e050c0b483011a56215c32488a281c30e9404185e4818b002c71440bb8e9e4a3a045c3a5004501b600587832b99005600590a1199e24fc8f0400b8046181400a83810d060314070839d0e36428410d858100161a043c183a501960eb4036808b125a09cc4a389670175038600a90a10d06031410d858100161a043c180f3278e0e943708d57000e0fec3ee8fb881bb135c39e820d092d005634180c50436160400a800b0f06037407990a11d32) (q (ReplayFast.packedGroup 6 0x15744078a230b9a54c4576849b0952072c99a8af7008604a47db41cb80a22bcc99a8af70ab629ea028c051044201441c190a10396019a028c0512142019c0e58ae10b9a29ec0c7855726b200cc072801e8397173413a82b7159901462e6849d0af207140e5839d14f62bdc33b943f15e200e402885d883972b840e295ed14f5071e2588442838b008c0d941c3992e168a0e0c11315562ab42518aa683731da40cf84d6835f04d40bcc12f07b505ae1a195fe82430bb41d140d9866a1be206bc49d287d02160e1806d81ae4cd42768085067a025403682290dd210240c8877f2299035e04280d700da08a426886b10e02036424a84d713fe5014b9184bd0a62133c37b850081b30214268833d0efe01b411484091a7621cc92388bc810b0214a1984d0810b01b4114808509da1ba43b8840903221dd48a64085a66a042404240d780da08a4204854d0aa6134499a84ec80db102406b806d09da1dc41cb80d90fa60484067853107321ac2090c71d0cad0366a1986b101af035c276806d8de64cd4850806d010b021425540d781ae13442ae84a902d612ac5b786750812156c1358275209a14c206bc57901ae4da426b40d781b2035c19e40d988124f64af0853081af10241d982710e021b0c09080d6810b134402ac08500aa02ac33d84090eea284c15f849d2a72128c19b8dab01f621ac0e140858156148c33d81b9010a015405585230cf61024b9082bf10ea54e445381ab141a036492d921506320d0c0bc86c481b342841cd8e130ac20d92042c055015607040e281af10fa205c042925b1436006ca9c93d90385021633d8523038a06bc43a88a70356036443e881703fa1ad4344805502461de42e58085242a0b7c45883b70d8a295c2fa8343145507160558408838302ac291867b0373482c06c8321044e22ac43c8409035f148cb9040d98156283202ac67b0d6a0154344820680ab02ac02a85470a92102450a86f32da60afc50740558cf6148c05580550ef215f443a885509f2229c0d584b1026a28349058a131f9212cc2b08a1480ab1dd410384952142148c3bc885307b204d47e4805501b102ae29187790cf61ad409781f30aae2df409a80ff10a621cc34483d9248e06e40e08fc900aa07cc850856108c602ac0d78191093a08a20e0c12f026a3ed20dcc67b0a4604bc09a80ff00524284b4041ab8642089a0d3c03304d104ae0958066834b09d40334199873230da0bdc77d2c72062a0bbc699065605da0bcc5f501f505de2fa86c682b72074011412b842a056a076c53f0c12119a054c0330055024618088691a56229c32686be808b54a40228cc280cf00c414c4063825e2e7202fc05f16d2018c0c78aac80c70bfc0e98a5500be4cd4a988b7b00ce457441f924700c62e32033c2ff03a6295499a8b8d00be2da42968aad03ea156c095876b056e3282031caad01da0c1202fc6870aba017c2ec88cf014a0b1ca03405f85fe09d495b403784c21f0a01ac023253600e2019c0630066376c2e88035051204d402f403582f2019c35a8031006617446ed803519aa0a2401b809123a500de18792f9006e075c0ef85a50b5609fc0bb80a882f3019c35a85390065019e0198ddb00ce52e4043826702f201fc0198ddb2972099c0a181e682f317445e68209078e18ca033c033006a019ca5b4177886216c20b8ca5303320e8207bcbe30df903be92c81c480cf096404380331bb6019c03f81ad012302443e18285038901fe343825323a5019e1338259010e00cc2e88ddb07f2047494980ef00ce100c03f81890f123e5c4a587d480ff428401884690a8e118c20d807f01ee1bf418185a5086630ea07bc7d501ae28f4a1b82bf03ca12ea03fc07f0faa251ca1b82ab086d01fe37e83030b4a47ba033c0331bb6099c0a1811d04b2021c2e8867107f24284207849500fe0e0c14282a90faa0f1437e94850f160e643f481eb0dc21a442168067074e0c7c53680f714720adc27640f78ee2291c94888bb116621e407b97790c7228d2033c06702e20adc27384e3287e10120b8c06716222c3ca1f8a8480ff099c12c80331bb6047437680870ba220743ea807f128e0ab42d881d903be04d47fc409f8bea0b92019d35100660fe4850807985d6193c2d6403387f2599409a808700f205c40bb817b02f20a14019809f077a489c4a2803906ea0a7c1874179826a05ec0bb817100f2021cb32803107f200d48508299061604e49ad83f1244e2514088859d02f206940d3839d06ea48543878169014a1ee4060833715c21734578820115dd069e1d08a530eae1d646b4854b251e2d34154878d008d06965e6874905ae0694b784179810e4d6c2cf80350272044403c830b128a4d440bd81772cca0fe40bc9349086e360459a83a1039607120bcc3f1027216640e0906e821b13343e1804681eb0e741cc87e081b300c423140bd806211a2057c29b0f85020619c91e480f700e41a785710e3901ce15582770471015622484410ac210ec38c87210e561c9c02a80d926a201cc208405580aa11242b087210e561c9c0d38073890649ba02ac00b03aa11242b0843b0e321cac39380550ba200d49ad868b053201ec331951106e60a0405340558882078a024c243009e01542508b74800f02bc850803d0ba202f400580070e561c8409a813903aa4f9c14c81a702f20ec4151801c800f) (ReplayFast.packedGroup 6 0x51e200dc05d09aa021427f80810b26006a042c0810ee600e4290808500da06640678630810b387c290408183e6148202ec05d152207f47b88093007219d42aa808101a2232434b8a8b03ee0ce450540818aaa19d42918873113621d445380390c9e17045088741070630dc04080848127127401c95a7090a282c0fb8a8a80bb01742ac849d24d2026c439889b0cfe0e5c2ac877311961c4c3278741007222dc58f8399186e06ba02ec3970ab207f42bc8687093a49a4b18809310ea21c4325864f0e821d1445387b50335015e06b8b26805f0af4036402b8c0a008a012c0250ade0f8a012c5c72616061401282050c15009624a80030822097c01283f307de00ac2f090a1030a015c93f829108c607b4241839f123e1c946b887a505b60854142804724d6076a012c243092a000c20885e121420614091838302b20092015c003092a097c12184110bc242840c2812326160e0c0ac802f004b017411e84970cb21cf4089802b2e3e20543e380250a8e015e1488468804b06c40da818d01ce00945de402f8852124a001d2830c0a000c05883fd080e102c1ec80bb0312030c01780cd02c201b402b8a65288e00c410e80ef0f8602da02bc2911c7100be205840707fa02c400192830c0a02ec5e6839901860624850802f091a111410e80c9016a015c0b58a651c7201b43288cee819306240178bcd0c12543c33e81ad14ca015c02340c3a6162ac4101861081774a0c302800301620ff4203840b01762ac430493470186032402381bb05221fea064c40b080e02c405d92831562030c00183d9019a4c2c30283fd047a1e94248875f1b19030e1858e4c81774a0c30280bb0f7e000c14880b1080e102c09a80b4817702c494186050816171401691d300060ff42038291016f011c05a87fb024a047a016c6210cd5000e12080310162101c20580c3266a2f341f4800307ce03ac71c87fb19e6534c1c880b680071714061803121420fa42fe891f0162102c10e819504862f3499a804100ce0ff420386091a7a04d409c809702b20dcc05d85ab0cde0b44016814f000642a47f68047005642d401284888177102c05890a1043a030c1f48135261601040ca830b1a7a44bc1fe860901762f3499a85c5236a092435440c387d2087402080b107fa101c2e2840b0d12030c2b986091a7a04d418591c51c9a4c2c978816d23b61e943cc9098818702c410e868900820ff42e283e70c5a256426480c1077e0ef467e874f039e0c5408640c182da1ae205ec6af1fa102ee9a38124816b011c015824502be1fec03640918bbe06fc11b407f806601fc19b8321067201b40488df91482094c15b8a3881232f3421a80910f7d01fe05a8bcd00fe10d205ac45714e60adc18f80d91682094c5af409584de4352048c31923a608ac134408d8b8e460a031c0c10001014600a838300161e0c4b7839d027a018a000c0230002023405280b500a2155c2264051812a13c431b85230c3a18ac02885f50efa0244147887510e221dc42a88a7107a219444e81770caa114405e852d018602ec19740c3907a18dca23920b07c212c423a8471039203243068425104a20d444980c30336189c34986950b35030e30686292ad616ec27b40bd807201442fa818101760cbca23920b07c212c4aab844d032650642bd8219056102ee19b8cba812b148c04881c3012a168c1f0832f26d2060408785490a0502d615e8050812b0fbc0e1409180a2024424e82ff0bea0254534844c812b024424e82ff066e0142048c001011b1d1c02840018952014406a8001093e54c404687e72d561d4415e8771065e060417f844d0d2e146405e85f50cea228a046c05101aa000424f9531014a0af435a8a51065e060404a806c800312a499a80512142000401180a5057a0d9c04881830a32203c8b9855d04464ce408784c52311000600080a480bf1c2c02f400180a2000405d84770e9a157485084a9011a511c0ab83f7016a10bc21684bf0e1a030c23440bb857a060205ad0a10952157423b845f0e9a0f7c2a1408d80020354028808d057a114422680d50cea01442fa877109520cac34c96db0d8222ac4218701101e0c5c2ae83e12a5a0602046caa516ee2d1c2ae96db101e293a000c0d500022a940468b47016a506425896db149e02ec3f340b5968e1a6435a8051016a17d406a877110d2229c827408d8002035455285530322482c258934310ca22cc2968aaf027609445b0838322d1000606a86e90a5a1dc499a80510c6e00e415e800110ca203445980f908a2482caab808d04a1000622680d50dd201442fa86b50ee25064258920b08a20a5c1d386990002134c0de40d5a66a1c1205ec4b30a32215c43294890a660f8420d848a812b19d4079409183061ddc04a82bd01aa0d9c380833b2a5d014653d805115e64cd457b81c50b9a12a405e8af102022bb40e58aef0122149c51183170fce05341f0874f038e1442048d0a100a22bcc25481c50d6a4cd457b8675012245dc70592e722e5072e05e8af100a22bcc048810115da18dc254933515ee07143bb86970a32373cb4a410180a22bcc25485a3266a2bdc37481cb038a070c24f848f07c22bbc20d84b30a320402048c1c500a22bcc99a8af70cea02f457887770b9a126c576849f15de1a5c9a68519012102f60288af3095242842ae81d507b202f20eac05115e6)))) (q (q (ReplayFast.packedGroup 6 0x428402b8015036614a409a80fb0cf603fc920968080af015c5138059036602ac50440598e0200740368057144e12749ec81092269015ea198700801f090c084878b073248ec02781cf03a20a1402b91f30bce18fc4ab85d1296e003c0f38de3047d015e3c5932107ea042c8d44051842a05641019393003a1a3c49b401da866003400e82030072540c0cc8087051a48c41f695030332080c146805103e6021c91893930eda30dc0fb82b701c6015c3298059019e162202cc203051a540c0439231186e038c0fb86770f9a22da02bc1f32bc216242ba85bd06421f12028c087246230dc15b804381c60ffc2028bb308250076036801b856e0036006801b2842020200dc093001a00745449335165a1dc400d8a310a4e017c593867f0ec1006e04984ff001a2a240f784a900364cd4596880f2d5615745958b4f164d007600680930952006c99a8b2d09fe00e400e849f1646126c7da804307b23b7409a8263064900760498a8901262c9400684a9266a2cb43b884ff03de00745188051164e1574bd1967b16550146049800d266a2cb42ad8b2500364d3425988690cfe590200ec093001a4cd45968039101e33842ae8b0d164e4d3407e81328037024c0978a88802f011c0af80a8801b024c04d800d0706006c00e8b2b002e0e7454495ed01610076049801b007200741aa8051018a2cb2028c09b0126006c27f849d15124ec4438883d007200741aa8605010e0bd407083e1094254b4591401d8126006c00e8b2d013613fc24e800d010a2a249d88873113621d442a87f50f7a0e0c0d18a31119a15641b180118a4a19fc0cb895f0ffa245427d86e70021007604d8093003613fc24e877d21420144544401b816e0032008d64d10360be40828ebe801b026c0068703010a006c8508039003a1a9c1a58010803b026c006801b0072207404d800d003a024c5188b0d063e5ada00ec09b001a006c381809307820214544801d012613fc24e83970cfe04bc02b80051c2a4b0417991c9087643fa00ec00d0136006c01c83550e06021485086a70023552c112812a801b024c006808101362cb400a805d01624c8c544400d81260164596809b002a003401c809300ba148c33d84ff2e4221d445381ab161a004485082330692019c13e8217003a01ac6ef40598072207404d80590185026e850809300722ca404080c70136032405f80c31032384c3bb8a350ce2149c54784b901762c4204dc0c701262ca404084fd0072066404d881d146a0d0c06181f5025a0cb458840c781262ca405bc3990101026e01c8093165202040cc8a3507324284033827b2f0e0ef41df8a8f167e07343a6862f06fa00f4a17850481270ecc12683b30136024c0ac80b70d3e4cd430a95e90c8d024e1d986b101361dfc1d98093266a031c19982bf0fc2185412696cb1022226c1b581d30a55031e04d864681872cf402e80168127030c04d809281870ecc34f40bf802e2cfa05bc00d002d026e15f80bf0136005428680b709fa14841ca80390c0a00243278653119502fe04d80150cfe143205bc09b002a143433f80390496143c18d87890136005428685210efe5b2c408889b06d602fa04dc2bf013613f405b850d0cfe1e241c1877f0a4207c409788d7017f11dc29540b7a14200e499a800b09e6199c0b18b11146a2a3c15c80b081370afc01c809b0a1a002c333852117f601b204dc1ff070600e43bf8703010a14845fd812f0cfe01b446b8087074a14ac070869d033902160428081165a0afc2864085802e02040588085057e026c5444085810202c427f85212bc20214986806c810b00e41aa84950281020605880b7017e540c05b80850186005e0408016818700e405880b7017e4e4c3b693a3010a2cfc27e8a8f03de033a05fc085147201b4a198a350136282a042d335010a28d408480c2816f02c405b80bf019203345a08b3f0a1a07d401c8a93078a063c1a18b15058a041c0638189094e2cc2066c0b7017e03240588039266a428459e826d073e2c4403382c5151e09acb0b838b291632da064c0392866160459f40bf82b202fc061c059001a005a05fc10900720c0c05b80b1017e21cc9238a930aae19a205fc50d166e147cb9040b7816250cc0fd80b7020502ee1a181b6816f02c43b880ce81632a1c0a980b1163e02dc0408b1d16421ddc01c93a3145e0f141a1867709722c2a05bc0b1163e18c499a8b1d00b20afc58b40b1817602dc0588b20816f00e42c080b6817750cc0a940b7962e0afc31840b182a62a1c58e86312a0628bc0588b190a3e03a2058c3030071005e00d8b408023004400b827b1eed017602e80b1057e2caa058c00d010b036c01c400d8072003469b826d08f10036049808500ba07f4058877900b2248c4928a310a52569c43a87bd1512068c05f8ba7027e19ec5348557031617cc429800d104621ba058ca910efa024c5958a37010a00e41368b1316ae566a049c2bf00b9021624e805c8103016402e801b057e2cb202cc01b00b2020451c8a9300720664590834f29360e0caf6408180ba006c02c849d0ef207f401c85292b4e21d4040834311aa2c52040c529036d016601c839f103201640558a0a80b300e41cf881904da11e402e8059093a05ea02cc0591509017600d84d50a1a017427f96c70a41017633d85230eee00e41cf808104da30dc287806d1b66) (q (ReplayFast.packedGroup 6 0x34408580fb2772067c292813b266a03e2013c001004e020c02b86df00664cec34e82f506de353c371405782fe0002013c08b0003000409a80268003009c02b800106324284031821702be03cc67096650266377c33d93e7233a193c05c40278002015c013813c80af000402b8061007a000418c90a100c6021c1b780b126160544018821701ce0c2c0a385e916b2582c0728d291e790186000802700af0c640228dfd0162474a013c00106322ac40314001800204d4013404da4ba4a0c2ce8c94808b069c02b4027804e000417e402780020d6c1b096c3042e085401380072cca5bbc03a80bd018604a2013c00106c2085c01380cb00ee06040228688804f4284000835b2d860d8410b8215004e019c0bb80c3017e045c05e8165024a1f74060870301325a02013c285023e032c93f81808003428401980310002085c10a80270152018499a804d0272011c98581150266039c69281bb01ca0512030c02721421a241068094809b009c0198184804f000410a90a1004e001c0268edd0c120184038933502321154947813902224acc04d407180c201c40004061800e000410b90a107060a14094816101e602040c687e2809b009c003800104ae085410b90a1009a0184051816d1b4202740b0838b02a61bd4b328096813b001c10a8031006605dc0bd8115015605d404e80e50bf5028e0038139022a111a030d0a1009a019c01380070002095c10a821700620fec22580a30e6e07640b68737087203b425485af041a444a026c027000e048c000821700660e0c142812902c203cc026841507c20184040d335073a03e4af6815280c303cc24a813b031a1dbc17d87f70fea21e44218813276218ecb6580f9094e0adc278404d892a048c1fd8609268e013499a8113032901360b084950276063417d87f710f24ec425480f8804f000412b8217006642849be928b004e01840388081014a05943a9804c814b4cd412b8215042e4284073817702c617a404dcacf153e01ac8b94071a142095c10a821702da2b3a030c001004e3b74019928b26fa095c10b828501aa01dc06e82470125009e019937d0002095c10a82170062428424a8061082a01c403384a90226026c3388689004e01dc0c4930707ee1ab40538467008b4ed4257402780c200cc000821704ae01c40188215214212a40ac824326fa026c338849501ce05dc0b185e900122a7c055806b038204bcb404009803e00240028027008a3ba46108ff681374284078816d0103368406e80d680e300cc945937d050a035403b80dd0326024a030c49500664df40008257042a085c121815907f6026c254811300e219c402c93470312039c0b1866300c101c6850807102da163c39b4071803e00240028173004e01c43d588910c9e020204dc3fb092a00cc945937d0002095c10b828501aa0374338805901264d1c99a81130311000605b8001006642840c2930b02464a0c20a80a502d200e43bd83912d96026c40982850fea0354ac88d62816f0d6494180010066428420a816900720e440668285016e060c06a966526f902de14285eb0d3a02da066c24f00cd02de019937d00720a142f680b70ea21d6406682130ba20aba0cac0f30cf606220c9c723083a1a2a0c8d29d266600e406b400d834a0032046c08d0019007614d801c805b00b40064075853601d2039c073001903d614d80f481970a6c065407b853601ea077c0ef0019037614d80dc829f053c0064039853600e209bc29b026d063e164800c831b0a6c3f0404d853601320c5c2530019054e14d815283130a6c3d341838e2200320c0c29b06f105f6496800c81a7034c006417b84e600320bbc2c70019006600c800c82c70aac0064161853609320afc29b02f9055e14d87d4829b0a6c6d441419a0a0032053c29b014d04fe14d8386827b0a6c3df413b85361852099c29b0f6904a69cc800c824b4de4006411f859e0032087d26b001904366eb800c82170a6c38a4107928e0032082d4370019040e14d847c80ef0a6c03b41018536076a07ec29b0d7503ee14d86b081f30a6c34f40f385361a1a075c86b001903a6498800c81cf24bc00640e1a362003206dd34900190366462800c81af0ab400640d5854e0032068c2a90019033631f800c819308b400640c7845e0032062c6430019030e13c800c817f09dc00640bb8542003205bd1f3001902c6115800c815b337400f40ab857e1b4204dc0090c9e425a00bc0170489026653293350159024eb7683a0810b0f741fd81a914c902068009119043e442a035c5170a46410a02fc02b044501662a8800b0f01015e027801b80be01ac02c801b00ae1cfc53c405f80be4f64006801b013101ae00d806b14fd016e9ec800c80b30164541801b80b2016c00d8aeb0716016402d801b15d6063c03584a5160e12743be80570b1604a4470401b80b2016c252805f27b2006a02dc05700d6017c02c80230366387c01c93d9004606cc5738dc9031e0e3c02d406ba866017e011805f00b2129402b8001036657a42ea405f857e000202eccb90019016602c802306c2015c02c800100ba04a415f85d480bb016402b80010662116a02cd33500b2015c3368a7f025204241cf8f2103662f3493681cf00ba158409a867b2cf6001407f8aff07163e0457383650a21017699a8bcd073e42841cd891b15ce001c1b64059873e) (ReplayFast.packedGroup 6 0x24316800b0022005600185b680170004002802b2142017c9968137001a0242004c0070002001401590a10b8e0874033800b042a00540c2930b0036057c0738163003224dc2f482050f4a00240a7401b829606842fb4019800a00040038031005608748508015030a4c2c091800b042a062c0b180d70032054449b8da10ece484415f82050cf2007c6cb8b8901ca58d200cc0052142062c006944a802b000400280070016085412190a1005608742e38159000602a4023930b002605b499a801529a204cc99a800100564284006810702c62a7c059806a802b4cd46d0813301ad004e84b8c7908fe4232005c56f25ed00265ac8028800f0004002802b000e00f42e392f700160024008d1d3027a00b2004c03d0262000497b82850b8e31dc002802b008e00440a693350011004601e800100560354068810f031e07443a8927f0b1a2992005c001000e00f497b828518ee001401585f1004a4c2c06a80f30016057ca7f83e5029657fc348811302de17dc08080f526b9002e003800118ee0a14002930b01aa4a142e3802b008e002499a81328013024c0c69037053a3fd2003c009050a001c0008005005608742e380030016062c0c78105003200fc53284a91e35002e07d813d002d00261428007000a2ac2003c001000a00ac09b808c800b00cc000802b000a00049ed82650b8e4bdcb06821d171e088c01c80350026043402d82d91baa4df41ae400580024f6c000826500021eb410940018066002400080050f16042400386ff0dbd001e044878b000e0d4c1a891e1003650bc289804e800b00240058001000a003e0288134800b002c0028045001200040ac8203261648c40c38149007a4c4c00e8072800b0024007801b25064a540028414801f002400092310099002e00480010236002409a80090632048c0008159068a37cc005804f003a5bc40d9805b020a1b943bb8a4d111a0bec0f787f710864a0c20a83e12a5a2bf40678ae280170134004c03300120004005804502b2080c601801d24761d4406b400b801e002c004821700022f3407b8009001e14f4000400f801200040058051001e0ca400a8011003900560048001065200c402890a101d60054107807d0cc9005600080eb00b60024194803100a22f341e290a1048a472c29a8eff05de2292007c00900022f34007801d002a2e1c096819f048a0c7c01d40158002002c007801d00120144008c2b70eb60ce4050807e801f0024005828500020e6410a8217006201445e683c5214203ac06480c701b6153c00783c50f42105496585b700220b4c16a85ab04b9004629a8121006e037c383400f8f4214d439c844b0872049c68a85ae801700240008bcd0016003c19483bd077e382c0e7874f03ce0c4c98294b6801f00240008bcd030a006c00786888017002400080112936006c73b800b0152091412a81dc802300e4000839900120f14008801b001e0a1406d87a1002a00846ae845c80430cd4017401580360e645e683c5063a14d40548069005d004610192d118065b8491d80e1050a08e2005c20f1c21002600090a1001200e41a880770016095c10b801100de1a22008d27100720d4403b8343069e00443c38e130e62121c3568a6516e5004601c8351069e01ec15b8014801700e41a8834307320e7c15b80108013428400080330012019c938815b017e002c1a78257042e0854011926d00ba07340e781d1041605f47fc802102aa2994b40953d0f5e04b402a40238002428400480670016095c082821506860d3c05f80c302b649c4018803300b61a243cd85350e72008c3448078804710e4225808511022dcc17985ae8017056c019805b0046006c1ae804f064e0c1c05d80270f0e012c16582e50b96095400540278d12027c550402382b600c401983451be61f0401181b32de22934a2786e4804700cc0278327011e0a0a004c0310066000402d90a1050a0e7c06d8009069e0d0c1a88257042e085400c80110d12058c08380d501a203640ec8759018a008c2f491cc804750cc0dc8739089657d404285af11010026019802325061a24004801b057a1c7400ac0ff0cf6028422b4011808605e4071400b85de3912004c345069e080c2a2937d00ca0642000c0530001001608a804880030004004800b0046009c00280452142005408580cb01f604ec122854702ae08c43538ba501f207e439f887510e6054c3de87f510aa491c44d822502560e0c00881b502c100560008009004600cc2e88215004e0014022800100460324004800b176a2f8c020811d082a473412e80e88013000436f80058082009c00090a10046090c019803104ae085400a86d30016079c5f197511dba1054330841d020605dc0a08285263a0024096800516e25a0200ac0010046095c01380148013142400440158046085410b8057050a0052020c04100a7009c09a4041804e014c00090a102864a4c0208023006600c402c844b016a057403040598196034c3ee81e88083000402986df0b9e19c408e92930286009c02283d90046311434686a1083a0f543b68a170082016408580fb0276364407c4059819205c2029ccb10082174c013800100a6005600a805880c30014679871c80b31f740b6800480a732c402085d3004e000414280570da61b340058059188a2f8c02983af028204fc08580fb01fa146c9dc4057ac5a))) (q (ReplayFast.packedGroup 2 0x4ee2004c005002a0002003c0050002000c0158137043a03ba001c033001204d40048001000a00ac2e3821d001600442fe800323a64f9c0b34003a14200040028007001200c40058011048600ac10e80030152091400b806d002603ec07282e30316003464d8ef6802300ac920400b8002001401585c7000e) (q (ReplayFast.packedGroup 1 0x140074009800e4bfc000400780060004002802b000e0024107821d00a203bc00e80af067202b40028003078a0004015821d01de05ac53282852a7a) (ReplayFast.packedGroup 0 0x19800700020014015853d0005001e00380030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40152 : (runProg 6 (evenMask 217) (s40152,get4 s40152 0) p40152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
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
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h56 h78 h82 h86 h88 h90 h100 h102 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s40152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z7351,(R u1 Z3 1)⟩,⟨(R u79 Z789 79),Z4897,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1850 100),Z6028,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2688,(R Z6675 u108 108),Z2688,Z2688⟩⟩,⟨⟨Z184,Z3767,Z7622,Z184⟩,⟨Z1063,(R Z5071 u78 78),Z1063,Z1063⟩,⟨Z2013,(R Z6150 u108 108),Z2013,Z2013⟩,⟨Z2992,Z6822,Z2992,Z2992⟩⟩,⟨⟨(R Z403 u88 88),Z4120,(R Z7718 u108 108),(R Z403 u88 88)⟩,⟨Z1363,Z5302,Z1363,Z1363⟩,⟨Z2203,Z6416,Z2203,Z2203⟩,⟨Z3175,Z6975,Z3175,Z3175⟩⟩,⟨⟨(R Z613 u108 108),Z4739,Z7832,(R Z613 u108 108)⟩,⟨Z1499,Z5741,Z1499,Z1499⟩,⟨Z2477,Z6562,Z2477,Z2477⟩,⟨(R u63 Z3274 63),Z7112,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3639,Z7387,(R (R u65 Z34 65) u81 81)⟩,⟨Z934,Z4925,Z934,Z934⟩,⟨(R Z1893 u38 38),Z6064,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6702,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,Z7648,(R u65 Z233 65)⟩,⟨Z1168,(R Z5136 u78 78),Z1168,Z1168⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6246,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3045 127),Z6841,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4252,Z7741,Z455⟩,⟨(R u26 Z1398 26),Z5453,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2252,Z6463,Z2252,Z2252⟩,⟨Z3215,Z7000,Z3215,Z3215⟩⟩,⟨⟨Z676,(R Z4764 u78 78),Z7850,Z676⟩,⟨(R (R Z1549 u78 78) u90 90),Z5853,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2527 113),Z6594,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z7131,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3684,Z7451,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z969 u81 81),Z4990,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1955 102),Z6090,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),Z6732,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3881,(R Z7673 u108 108),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5186 u78 78),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2125,Z6286,Z2125,Z2125⟩,⟨Z3093,(R Z6875 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z518 15),Z4472,Z7765,(R u15 Z518 15)⟩,⟨Z1414,Z5508,Z1414,Z1414⟩,⟨Z2344,Z6506,Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z7031,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4808,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1655,Z5970,Z1655,Z1655⟩,⟨(R u113 Z2568 113),Z6623,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,Z7159,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3727,Z7577,Z139⟩,⟨Z1006,Z5042,Z1006,Z1006⟩,⟨(R u102 Z1972 102),Z6123,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2946 113),Z6769,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4020,Z7694,(R u24 Z356 24)⟩,⟨(R u26 Z1292 26),Z5247,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u42 Z2146 42),(R Z6330 u108 108),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3122 u108 108),Z6898,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z581,Z4644,(R Z7810 u108 108),Z581⟩,⟨(R Z1446 u90 90),Z5655,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u102 Z2382 102),Z6536,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),Z7081,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4851,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z6007,Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6646,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,Z7320,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7359,(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z4904 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1857 100),Z6038,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2700,(R Z6680 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z188,Z3793,Z7631,Z188⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5091 u78 78),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2022,Z6156,Z2022,Z2022⟩,⟨(R (R Z3014 u90 90) u106 106),Z6826,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4148 u78 78),(R Z7724 u108 108),(R u1 Z414 1)⟩,⟨Z1375,Z5312,Z1375,Z1375⟩,⟨Z2229,(R Z6430 u108 108),Z2229,Z2229⟩,⟨Z3195,Z6980,Z3195,Z3195⟩⟩,⟨⟨(R Z617 u108 108),Z4746,(R Z7836 u108 108),(R Z617 u108 108)⟩,⟨Z1504,Z5748,Z1504,Z1504⟩,⟨(R Z2501 u108 108),Z6567,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3296 127),Z7116,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7391 u108 108),(R u1 Z39 1)⟩,⟨Z941,Z4935,Z941,Z941⟩,⟨(R u102 Z1900 102),Z6071,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6708,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3861,Z7653,Z244⟩,⟨(R Z1177 u88 88),(R Z5143 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6256,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u127 Z3056 127),Z6846,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4348,Z7752,(R u26 Z471 26)⟩,⟨Z1402,Z5460,Z1402,Z1402⟩,⟨Z2261,(R Z6474 u108 108),Z2261,Z2261⟩,⟨Z3221,(R Z7017 u108 108),Z3221,Z3221⟩⟩,⟨⟨Z690,Z4771,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5859,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6600,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z7135,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,Z7472,(R u1 Z100 1)⟩,⟨(R u24 Z977 24),Z4998,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1959 102),Z6095,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u56 Z2860 56),Z6737,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R Z7679 u108 108),(R u15 Z315 15)⟩,⟨Z1261,Z5209,Z1261,Z1261⟩,⟨(R Z2133 u106 106),Z6298,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3097,Z6880,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z543 79),Z4500,Z7780,(R u79 Z543 79)⟩,⟨Z1428,Z5602,Z1428,Z1428⟩,⟨(R u42 Z2349 42),(R Z6514 u108 108),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3242 63),Z7036,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4826,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5984,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6628,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3458,(R Z7163 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3737,Z7584,Z158⟩,⟨(R Z1021 u88 88),Z5047,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1976 102),Z6127,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2955 113),Z6781,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4044,(R Z7700 u108 108),(R u24 Z369 24)⟩,⟨(R u26 Z1300 26),Z5256,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u42 Z2150 42),Z6342,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3127 63),Z6921,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z588,Z4688,Z7819,Z588⟩,⟨Z1469,Z5661,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6543,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3262 127),Z7098,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4857,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z6012 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),Z6652,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3545,Z7333,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7368,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4913 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6054,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u49 Z2719 49),(R Z6686 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,(R Z7638 u108 108),(R u1 Z200 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5100 u78 78),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2028,Z6162,Z2028,Z2028⟩,⟨Z3018,Z6830,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u78 78),Z7728,(R u65 Z437 65)⟩,⟨Z1389,Z5439,Z1389,Z1389⟩,⟨(R Z2238 u108 108),Z6442,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3199,Z6988,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z622 15),(R Z4751 u78 78),Z7841,(R u15 Z622 15)⟩,⟨(R u26 Z1512 26),Z5824,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2505 u108 108),Z6575,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3317,Z7121,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7422,(R u65 Z62 65)⟩,⟨Z951,Z4955,Z951,Z951⟩,⟨(R u102 Z1907 102),Z6078,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6713,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3868,Z7664,(R Z269 u38 38)⟩,⟨(R u24 Z1188 24),(R Z5166 u78 78),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6864 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4424,Z7756,(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1406 26),Z5487,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2316,Z6486,Z2316,Z2316⟩,⟨Z3225,Z7021,Z3225,Z3225⟩⟩,⟨⟨Z694,Z4778,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5871,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6611 u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3375,Z7151,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R Z7481 u108 108),(R u65 Z116 65)⟩,⟨(R u24 Z987 24),Z5006,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1964 102),Z6100,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z6743 u108 108),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u79 Z335 79),Z3984,Z7684,(R u79 Z335 79)⟩,⟨Z1280,Z5218,Z1280,Z1280⟩,⟨(R u42 Z2138 42),Z6306,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3108,Z6885,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4532,(R Z7789 u108 108),(R u79 Z551 79)⟩,⟨Z1438,Z5628,Z1438,Z1438⟩,⟨(R u42 Z2355 42),Z6520,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3250 127),Z7060,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4834,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6634 u108 108),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3465,Z7167,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3758,Z7590,(R Z165 u36 36)⟩,⟨(R Z1046 u22 22),Z5053,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1998,Z6132,Z1998,Z1998⟩,⟨Z2965,Z6807,Z2965,Z2965⟩⟩,⟨⟨Z380,Z4076,Z7709,Z380⟩,⟨(R u26 (R Z1309 u18 18) 26),Z5263,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u42 Z2154 42),Z6402,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3152 127),Z6930,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z593,Z4708,(R Z7823 u108 108),Z593⟩,⟨Z1480,Z5704,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6548,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u56 Z3266 56) 63),Z7103,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4879,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),Z6019,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2647,Z6659,Z2647,Z2647⟩,⟨Z3563,Z7340,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7380,(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z909 82) 86),(R Z4919 u78 78),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R (R u100 Z1870 100) u108 108),Z6059,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3817,Z7642,(R u65 Z225 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5125 u78 78),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2039,Z6168,Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z6835,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4208,Z7732,(R u65 Z447 65)⟩,⟨Z1394,Z5448,Z1394,Z1394⟩,⟨(R u42 Z2245 42),Z6452,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3209,Z6994,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R Z4757 u78 78),(R Z7845 u108 108),(R u79 Z658 79)⟩,⟨(R u86 Z1528 86),Z5830,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2514 49),Z6587,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7125,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7439 u108 108),(R u65 Z66 65)⟩,⟨(R Z964 u81 81),Z4965,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1951 102),(R Z6083 u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6726 u108 108),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3876,Z7669,(R (R Z273 u22 22) u38 38)⟩,⟨(R u24 Z1199 24),(R Z5178 u78 78),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2096,Z6280,Z2096,Z2096⟩,⟨Z3086,Z6868,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4452,(R Z7760 u108 108),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u26 Z1410 26),Z5499,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2327,Z6494,Z2327,Z2327⟩,⟨Z3229,Z7026,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z726 15),Z4800,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1644,Z5954,Z1644,Z1644⟩,⟨(R u49 Z2544 49),Z6618,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,Z7155,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7488,(R u65 Z127 65)⟩,⟨(R u82 Z999 82),Z5030,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1968 102),Z6112,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2920 49),Z6747,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4004,Z7690,(R u79 Z344 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5241,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2142 42),Z6318,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3118 u108 108),Z6894,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z565,Z4552,Z7801,Z565⟩,⟨(R Z1442 u90 90),Z5641,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2364,Z6530,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z7067,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4843,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6640,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3501,Z7171,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3762,(R Z7613 u108 108),(R u100 Z176 100)⟩,⟨(R u86 Z1053 86),(R Z5061 u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2006,Z6143,Z2006,Z2006⟩,⟨(R u26 Z2980 26),Z6818,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z394,Z4104,Z7714,Z394⟩,⟨(R u26 (R Z1313 u18 18) 26),Z5286,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨(R u42 Z2159 42),Z6408,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3163 127),Z6964,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z603,(R Z4733 u78 78),Z7828,Z603⟩,⟨Z1494,Z5728,Z1494,Z1494⟩,⟨Z2454,Z6556,Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z7107,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4890,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z6023,Z1817,Z1817⟩,⟨(R u100 Z2681 100),Z6668,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3572,Z7344,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7355,(R u1 Z4 1)⟩,⟨(R u79 Z790 79),Z4899,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1851 100),Z6030,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2689 100),(R Z6676 u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3769,(R Z7625 u108 108),(R u100 Z185 100)⟩,⟨(R Z1075 u81 81),(R Z5072 u78 78),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2015,(R Z6151 u108 108),Z2015,Z2015⟩,⟨Z3002,Z6823,Z3002,Z3002⟩⟩,⟨⟨(R Z404 u88 88),(R Z4124 u78 78),Z7720,(R Z404 u88 88)⟩,⟨Z1364,Z5303,Z1364,Z1364⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,⟨Z3177,(R Z6977 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z614 u108 108),Z4740,(R Z7833 u108 108),(R Z614 u108 108)⟩,⟨Z1500,Z5743,Z1500,Z1500⟩,⟨Z2478,Z6563,Z2478,Z2478⟩,⟨(R u127 Z3291 127),(R Z7113 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7388 u108 108),Z35⟩,⟨Z935,Z4926,Z935,Z935⟩,⟨(R Z1894 u38 38),Z6066,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6703,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3858,Z7649,(R u65 Z237 65)⟩,⟨Z1171,(R Z5137 u78 78),Z1171,Z1171⟩,⟨(R u102 Z2058 102),Z6248,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3049 127),Z6842,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4325,Z7746,Z459⟩,⟨Z1399,Z5456,Z1399,Z1399⟩,⟨(R u42 Z2254 42),Z6464,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3216,Z7002,Z3216,Z3216⟩⟩,⟨⟨Z682,(R Z4766 u78 78),Z7851,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5855,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6595,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z7132 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7456 u108 108),Z88⟩,⟨Z970,Z4991,Z970,Z970⟩,⟨(R u102 Z1956 102),Z6091,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),Z6733,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3882,Z7674,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1235,(R Z5188 u78 78),Z1235,Z1235⟩,⟨Z2128,Z6288,Z2128,Z2128⟩,⟨Z3094,(R Z6876 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z519 15),Z4484,Z7766,(R u15 Z519 15)⟩,⟨Z1425,Z5587,Z1425,Z1425⟩,⟨Z2345,Z6507,Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z7032,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4809,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),Z5978,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2569 113),Z6624,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7160,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3729,Z7578,Z141⟩,⟨(R u82 Z1010 82),Z5043,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1973 102),Z6124,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2947 113),(R Z6774 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4028,Z7695,(R u24 Z359 24)⟩,⟨(R u26 Z1294 26),Z5250,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u42 Z2147 42),Z6336,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z3123 u108 108),Z6899,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z585,Z4648,(R Z7811 u108 108),Z585⟩,⟨Z1447,Z5657,Z1447,Z1447⟩,⟨(R u102 Z2388 102),Z6538,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3259 127),Z7095,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4853,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1782,Z6008,Z1782,Z1782⟩,⟨(R u113 Z2624 113),Z6647,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,Z7322,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7360,(R u1 Z12 1)⟩,⟨(R u79 Z794 79),(R Z4906 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1860 100),Z6040,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2705 49),(R Z6682 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z194,Z3794,Z7632,Z194⟩,⟨(R u86 Z1110 86),(R Z5096 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2024,Z6158,Z2024,Z2024⟩,⟨(R (R Z3015 u90 90) u106 106),Z6827,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4160 u78 78),(R Z7725 u108 108),(R u1 Z415 1)⟩,⟨Z1376,Z5431,Z1376,Z1376⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨Z3196,Z6981,Z3196,Z3196⟩⟩,⟨⟨Z618,Z4747,Z7837,Z618⟩,⟨(R u26 Z1506 26),Z5749,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2502 u108 108),Z6568,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3297 127),Z7117,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7395,(R u1 Z40 1)⟩,⟨Z948,Z4936,Z948,Z948⟩,⟨(R u102 Z1901 102),Z6074,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2787 102),Z6710,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z247,Z3863,(R Z7655 u108 108),Z247⟩,⟨(R Z1179 u88 88),(R Z5144 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6262,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u127 Z3057 127),Z6847,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4356,Z7753,(R u42 Z472 42)⟩,⟨Z1403,Z5462,Z1403,Z1403⟩,⟨(R Z2267 u36 36),(R Z6476 u108 108),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3222,Z7018,Z3222,Z3222⟩⟩,⟨⟨Z691,Z4772,Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5862,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6603,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,Z7136,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,Z7477,(R u1 Z102 1)⟩,⟨Z978,Z5000,Z978,Z978⟩,⟨(R u102 Z1961 102),Z6096,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 (R u24 Z2863 24) 56),Z6738,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u15 Z320 15),Z3930,(R Z7680 u108 108),(R u15 Z320 15)⟩,⟨Z1273,Z5210,Z1273,Z1273⟩,⟨(R Z2134 u106 106),Z6300,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3099,Z6881,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z544 79),Z4508,Z7781,(R u79 Z544 79)⟩,⟨Z1429,Z5604,Z1429,Z1429⟩,⟨Z2351,(R Z6516 u108 108),Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z7056,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4827,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5986,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6631,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,(R Z7164 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3739,Z7585,Z162⟩,⟨Z1023,Z5049,Z1023,Z1023⟩,⟨Z1977,Z6128,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6791,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4048,Z7702,(R u24 Z372 24)⟩,⟨(R u26 Z1301 26),Z5257,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u42 Z2151 42),Z6344,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3128 63),Z6925,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z589,Z4692,Z7820,Z589⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6544,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z7100,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z758,Z4858,Z758,Z758⟩,⟨(R Z1789 u36 36),Z6015,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6654 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,Z7335,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7375,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1867 100),Z6055,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2727 113),(R Z6688 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,Z7639,(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5101 u78 78),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2029,Z6163,Z2029,Z2029⟩,⟨(R u63 Z3019 63),Z6832,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4184 u78 78),Z7729,(R u65 Z440 65)⟩,⟨Z1390,Z5441,Z1390,Z1390⟩,⟨(R Z2240 u108 108),Z6444,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,Z6989,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),(R Z4753 u78 78),Z7842,(R u15 Z634 15)⟩,⟨(R u26 Z1513 26),Z5826,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7122,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R Z7429 u108 108),(R u65 Z63 65)⟩,⟨Z952,Z4960,Z952,Z952⟩,⟨Z1911,Z6079,Z1911,Z1911⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6719,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3873,Z7666,(R (R Z270 u22 22) u38 38)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5167 u78 78),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R u42 Z2084 42),(R Z6274 u108 108),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3068,Z6865,Z3068,Z3068⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4428,Z7757,(R (R Z507 u78 78) u106 106)⟩,⟨(R u26 Z1407 26),Z5495,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2317,Z6488,Z2317,Z2317⟩,⟨Z3226,(R Z7022 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z695,Z4780,Z695,Z695⟩,⟨Z1606,Z5883,Z1606,Z1606⟩,⟨Z2541,(R Z6612 u108 108),Z2541,Z2541⟩,⟨Z3378,Z7152,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R Z7482 u108 108),(R u65 Z117 65)⟩,⟨(R u24 Z988 24),Z5008,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1965 102),Z6106,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z6744,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u79 Z340 79),Z3991,Z7685,(R u79 Z340 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5220,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u42 Z2139 42),Z6310,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3110,Z6889,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),Z4536,(R Z7790 u108 108),(R u79 Z555 79)⟩,⟨Z1439,Z5630,Z1439,Z1439⟩,⟨Z2358,Z6522,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7063 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4836,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6635 u108 108),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3467,Z7168,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3759,Z7595,(R Z166 u36 36)⟩,⟨(R Z1048 u22 22),Z5056,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2001,Z6135,Z2001,Z2001⟩,⟨(R u26 Z2969 26),Z6808,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z383,Z4080,Z7710,Z383⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5264,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u42 Z2155 42),Z6404,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3153 127),Z6931,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z594,Z4716,(R Z7824 u108 108),Z594⟩,⟨Z1482,Z5707,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6551 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7104,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4881,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1798 100),Z6020,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u56 Z2658 56),Z6660,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3564,Z7341,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7381,(R u65 Z27 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4920 u78 78),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6696,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,Z7645,(R u65 Z226 65)⟩,⟨Z1129,(R Z5127 u78 78),Z1129,Z1129⟩,⟨(R u56 Z2040 56),Z6234,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u63 Z3031 63),Z6836,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4212,Z7734,(R u65 Z449 65)⟩,⟨(R u26 Z1395 26),Z5449,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u42 Z2246 42),Z6454,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3210,Z6995,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z659 79),(R Z4760 u78 78),(R Z7846 u108 108),(R u79 Z659 79)⟩,⟨Z1530,Z5831,Z1530,Z1530⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z7126,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3670,Z7440,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z965 u81 81),Z4980,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1952 102),(R Z6084 u108 108),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2826 63),Z6727,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3878,Z7670,(R u86 Z276 86)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5179 u78 78),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2109,Z6282,Z2109,Z2109⟩,⟨Z3087,(R Z6869 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4456,(R Z7761 u108 108),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1411,Z5502,Z1411,Z1411⟩,⟨Z2328,Z6495,Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R Z7028 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4801,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1645,Z5959,Z1645,Z1645⟩,⟨(R u49 Z2546 49),Z6619,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,Z7156,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7567,(R u65 Z128 65)⟩,⟨(R u82 Z1000 82),Z5031,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1969 102),Z6118,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2932 49),Z6766,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4005,Z7691,(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z5243,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2143 42),Z6322,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3119,Z6895,Z3119,Z3119⟩⟩,⟨⟨Z574,Z4628,Z7802,Z574⟩,⟨(R Z1443 u90 90),Z5643,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u42 Z2367 42),Z6532,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3255 127),Z7071,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4845,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5999,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z6642,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7172,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3763,Z7615,(R u100 Z177 100)⟩,⟨(R u86 Z1057 86),(R Z5062 u78 78),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2007,Z6144,Z2007,Z2007⟩,⟨(R u42 (R u26 Z2981 26) 42),Z6819,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨(R Z400 u88 88),Z4108,Z7715,(R Z400 u88 88)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5288,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u42 Z2162 42),Z6410,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u127 Z3164 127),Z6969,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z605,Z4734,Z7829,Z605⟩,⟨Z1495,Z5730,Z1495,Z1495⟩,⟨Z2465,Z6558,Z2465,Z2465⟩,⟨(R u63 Z3271 63),Z7108,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4892,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1845 100),Z6024,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2682,Z6670,Z2682,Z2682⟩,⟨Z3574,(R Z7348 u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7356,(R u1 Z5 1)⟩,⟨(R u79 Z791 79),Z4900,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1854 100),Z6031,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2693 100),(R Z6678 u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3773,(R Z7626 u108 108),(R u100 Z186 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5089 u78 78),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2016,(R Z6152 u108 108),Z2016,Z2016⟩,⟨(R Z3012 u106 106),(R Z6824 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4140 u78 78),Z7722,(R Z405 u88 88)⟩,⟨Z1366,Z5308,Z1366,Z1366⟩,⟨Z2211,Z6423,Z2211,Z2211⟩,⟨Z3182,Z6978,Z3182,Z3182⟩⟩,⟨⟨(R Z615 u108 108),Z4743,(R Z7834 u108 108),(R Z615 u108 108)⟩,⟨(R u26 Z1501 26),Z5745,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2479,Z6564,Z2479,Z2479⟩,⟨(R u127 Z3293 127),Z7114,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7389 u108 108),(R u1 Z36 1)⟩,⟨Z938,Z4931,Z938,Z938⟩,⟨(R Z1896 u38 38),Z6067,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6704,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3859,Z7650,(R u65 Z238 65)⟩,⟨Z1174,(R Z5140 u78 78),Z1174,Z1174⟩,⟨(R u102 Z2060 102),Z6250,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3050 127),(R Z6843 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4327,(R Z7749 u108 108),(R u26 Z465 26)⟩,⟨Z1400,Z5458,Z1400,Z1400⟩,⟨(R u42 Z2255 42),Z6467,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3219,Z7014,Z3219,Z3219⟩⟩,⟨⟨Z688,(R Z4767 u78 78),Z7852,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5856,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6596,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7466,(R u1 Z91 1)⟩,⟨(R u24 Z975 24),Z4996,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1957 102),Z6092,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),Z6735,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,Z7677,(R u15 Z308 15)⟩,⟨(R u26 Z1236 26),(R Z5189 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2130 u106 106),Z6290,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3095,(R Z6877 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z531 15),Z4492,Z7767,(R u15 Z531 15)⟩,⟨Z1426,Z5596,Z1426,Z1426⟩,⟨Z2347,Z6508,Z2347,Z2347⟩,⟨(R u63 Z3240 63),Z7033,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4811,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),Z5980,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2570 113),Z6626,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,Z7161,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z146,Z3733,Z7581,Z146⟩,⟨(R u82 Z1011 82),Z5045,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1974 102),Z6125,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u113 Z2952 113),Z6777,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4032,Z7696,(R u24 Z365 24)⟩,⟨(R u26 Z1295 26),Z5252,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u42 Z2148 42),Z6338,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3124,Z6900,Z3124,Z3124⟩⟩,⟨⟨Z586,Z4676,Z7813,Z586⟩,⟨Z1452,Z5658,Z1452,Z1452⟩,⟨(R (R Z2397 u78 78) u106 106),Z6539,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3260 127),Z7096,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4854,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R Z6010 u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),Z6648,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z7331,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7361,(R u1 Z18 1)⟩,⟨(R Z810 u78 78),(R Z4908 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u100 Z1863 100),Z6050,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2706 49),(R Z6683 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,Z7633,(R u1 Z195 1)⟩,⟨(R u86 Z1111 86),(R Z5097 u78 78),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2025,Z6159,Z2025,Z2025⟩,⟨(R (R Z3016 u90 90) u106 106),Z6828,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4168 u78 78),(R Z7726 u108 108),(R u1 Z426 1)⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z6438,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3197,Z6985,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z620 15),Z4749,Z7839,(R u15 Z620 15)⟩,⟨(R u26 Z1507 26),Z5752,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2503 u108 108),Z6570,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3300 127),Z7118,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7396,(R u1 Z42 1)⟩,⟨Z949,Z4953,Z949,Z949⟩,⟨(R u102 Z1905 102),Z6075,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6711,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z249,Z3864,Z7659,Z249⟩,⟨(R Z1180 u88 88),(R Z5146 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2071 102),Z6266,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z3061 127),(R Z6851 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4364,(R Z7754 u108 108),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1404,Z5463,Z1404,Z1404⟩,⟨Z2295,Z6480,Z2295,Z2295⟩,⟨Z3223,Z7019,Z3223,Z3223⟩⟩,⟨⟨Z692,Z4773,Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5864,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6608,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z7140 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R Z7479 u108 108),(R u1 Z104 1)⟩,⟨Z979,Z5001,Z979,Z979⟩,⟨(R u102 Z1962 102),Z6098,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 Z2871 56),Z6741,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u79 Z328 79),Z3976,(R Z7681 u108 108),(R u79 Z328 79)⟩,⟨Z1274,Z5211,Z1274,Z1274⟩,⟨Z2135,Z6302,Z2135,Z2135⟩,⟨Z3101,Z6882,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z545 79),Z4512,(R Z7787 u108 108),(R u79 Z545 79)⟩,⟨Z1430,Z5606,Z1430,Z1430⟩,⟨Z2352,Z6518,Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z7057,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4832,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5987,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6632,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3462,(R Z7165 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3741,Z7586,(R Z163 u36 36)⟩,⟨(R Z1044 u22 22),Z5050,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1978,Z6130,Z1978,Z1978⟩,⟨(R u113 Z2958 113),Z6792,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4052 u78 78),Z7705,(R u24 Z373 24)⟩,⟨(R u26 Z1304 26),Z5260,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u42 Z2152 42),Z6347,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 Z3140 63),(R Z6927 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z590,Z4696,Z7821,Z590⟩,⟨Z1471,Z5683,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6546,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z7101,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z759 15),Z4877,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,Z6016,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z6655 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,Z7336,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7376,(R u65 Z23 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z4916 u78 78),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6056,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2731 113),Z6691,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,Z7640,(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5115 u78 78),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2030,Z6164,Z2030,Z2030⟩,⟨(R u63 Z3023 63),Z6833,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4188 u78 78),Z7730,(R u65 Z441 65)⟩,⟨Z1392,Z5442,Z1392,Z1392⟩,⟨Z2241,Z6448,Z2241,Z2241⟩,⟨Z3201,Z6990,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4755 u78 78),(R Z7843 u108 108),(R u79 Z656 79)⟩,⟨Z1516,Z5827,Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R Z6583 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,(R Z7123 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3665,Z7431,(R u82 (R u65 Z64 65) 82)⟩,⟨Z960,Z4962,Z960,Z960⟩,⟨Z1917,Z6080,Z1917,Z1917⟩,⟨Z2806,Z6720,Z2806,Z2806⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3874,Z7667,(R (R Z271 u22 22) u38 38)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5168 u78 78),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u42 Z2089 42),(R Z6276 u108 108),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3071,Z6866,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z4440,Z7758,(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨(R u26 Z1408 26),Z5497,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2318,Z6490,Z2318,Z2318⟩,⟨Z3227,Z7024,Z3227,Z3227⟩⟩,⟨⟨Z696,Z4782,Z696,Z696⟩,⟨(R u24 Z1617 24),Z5911,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2542 49),Z6615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7153 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z7484,(R u65 Z118 65)⟩,⟨(R u24 Z989 24),Z5010,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1966 102),Z6108,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u56 Z2880 56),Z6745,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u79 Z341 79),Z3992,Z7686,(R u79 Z341 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5221,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u42 Z2140 42),Z6312,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3112,Z6890,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),Z4540,Z7796,(R u79 Z556 79)⟩,⟨Z1440,Z5638,Z1440,Z1440⟩,⟨(R u42 Z2360 42),Z6526,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3252 127),Z7065,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4837,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6636 u108 108),Z2594,Z2594⟩,⟨Z3498,Z7169,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3760,Z7596,(R Z167 u36 36)⟩,⟨(R u86 Z1051 86),(R Z5058 u78 78),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2002,Z6139,Z2002,Z2002⟩,⟨(R u42 Z2977 42),Z6816,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z390,Z4092,Z7712,Z390⟩,⟨(R u26 Z1311 26),Z5266,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u42 Z2156 42),Z6406,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3154 127),Z6944,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z599,Z4720,(R Z7825 u108 108),Z599⟩,⟨Z1483,Z5726,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6552 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z7105,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4882,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1799 100),Z6021,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u56 Z2665 56),Z6663,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3566,Z7342,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7382,(R u65 Z28 65)⟩,⟨Z917,Z4922,Z917,Z917⟩,⟨Z1886,Z6062,Z1886,Z1886⟩,⟨(R u113 Z2743 113),Z6698,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,Z7646,(R u65 Z227 65)⟩,⟨(R u24 Z1130 24),(R Z5132 u78 78),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u56 Z2050 56),Z6242,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 Z3036 63),Z6837,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4232,(R Z7736 u108 108),(R u65 Z450 65)⟩,⟨(R u26 Z1396 26),Z5450,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2248,Z6455,Z2248,Z2248⟩,⟨Z3213,(R Z6996 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),(R Z4762 u78 78),(R Z7847 u108 108),(R u79 Z660 79)⟩,⟨(R u86 Z1535 86),Z5833,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),Z6590,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,Z7127,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3680,Z7442,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z966 u81 81),Z4987,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1953 102),Z6087,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2846 127),Z6729,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3879,Z7671,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R Z5181 u78 78),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨Z2121,Z6283,Z2121,Z2121⟩,⟨Z3091,Z6872,Z3091,Z3091⟩⟩,⟨⟨Z512,Z4464,(R Z7762 u108 108),Z512⟩,⟨Z1412,Z5504,Z1412,Z1412⟩,⟨Z2342,Z6496,Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R Z7029 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4802,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),Z5960,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2547 49),Z6620,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,Z7157,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7571,(R u65 Z129 65)⟩,⟨Z1004,Z5032,Z1004,Z1004⟩,⟨(R u102 Z1970 102),Z6120,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2940 113),Z6767,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,Z4007,(R Z7692 u108 108),Z349⟩,⟨(R u26 Z1289 26),Z5245,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u42 Z2144 42),Z6323,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3120 u108 108),(R Z6896 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z579,Z4632,(R Z7808 u108 108),Z579⟩,⟨(R Z1444 u90 90),Z5648,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u102 Z2376 102),Z6534,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3256 127),(R Z7077 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4847,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6002,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2621 113),Z6643,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,Z7304,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3764,Z7616,(R u100 Z182 100)⟩,⟨(R u86 Z1058 86),(R Z5067 u78 78),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2009,Z6147,Z2009,Z2009⟩,⟨(R u42 Z2982 42),Z6820,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z401,Z4115,Z7716,Z401⟩,⟨Z1341,Z5291,Z1341,Z1341⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6970,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z608,Z4736,Z7830,Z608⟩,⟨Z1496,Z5738,Z1496,Z1496⟩,⟨Z2475,Z6559,Z2475,Z2475⟩,⟨(R u63 (R u56 Z3272 56) 63),Z7110,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4893,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1847 100),Z6026,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2683 100),Z6672,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3575,Z7349,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R Z7357 u108 108),(R u1 Z7 1)⟩,⟨(R u79 Z792 79),Z4903,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1856 100),Z6032,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2695 u120 120),(R Z6679 u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u100 Z187 100),Z3774,Z7629,(R u100 Z187 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5090 u78 78),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2019,Z6155,Z2019,Z2019⟩,⟨(R Z3013 u90 90),Z6825,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z406,(R Z4144 u78 78),(R Z7723 u108 108),Z406⟩,⟨Z1369,Z5309,Z1369,Z1369⟩,⟨Z2212,Z6428,Z2212,Z2212⟩,⟨Z3194,Z6979,Z3194,Z3194⟩⟩,⟨⟨(R Z616 u108 108),Z4745,(R Z7835 u108 108),(R Z616 u108 108)⟩,⟨Z1503,Z5746,Z1503,Z1503⟩,⟨Z2495,Z6566,Z2495,Z2495⟩,⟨(R u127 Z3294 127),Z7115,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7390 u108 108),(R u1 Z37 1)⟩,⟨Z940,Z4933,Z940,Z940⟩,⟨(R u102 Z1899 102),Z6068,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u56 Z2764 56),Z6707,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,Z7651,(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z5142 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2061 100),Z6252,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3051 127),Z6845,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u42 Z466 42),Z4328,Z7751,(R u42 Z466 42)⟩,⟨Z1401,Z5459,Z1401,Z1401⟩,⟨(R u42 Z2258 42),Z6472,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3220,Z7016,Z3220,Z3220⟩⟩,⟨⟨Z689,Z4769,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5858,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6599,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,Z7134,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z7471,(R u1 Z92 1)⟩,⟨(R u24 Z976 24),Z4997,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1958 102),Z6094,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2855 u120 120),Z6736,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R Z7678 u108 108),(R u15 Z309 15)⟩,⟨(R u26 Z1238 26),(R Z5192 u78 78),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2131 u106 106),Z6292,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3096,Z6879,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z539 79),Z4496,Z7768,(R u79 Z539 79)⟩,⟨Z1427,Z5600,Z1427,Z1427⟩,⟨Z2348,Z6512,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7034,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4812,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1659,Z5982,Z1659,Z1659⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6627,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3456,Z7162,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3735,(R Z7583 u108 108),Z152⟩,⟨(R u82 Z1012 82),Z5046,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1975 102),Z6126,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2953 113),Z6778,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z366,Z4036,Z7698,Z366⟩,⟨(R u26 Z1298 26),Z5254,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u42 Z2149 42),Z6340,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3125 63),Z6920,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z587,Z4680,Z7815,Z587⟩,⟨Z1468,Z5659,Z1468,Z1468⟩,⟨Z2401,Z6540,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z7097,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4855,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R Z6011 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),Z6651,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,Z7332,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7365 u108 108),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4910 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1865 100) u108 108),Z6052,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u49 Z2707 49),(R Z6684 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3799,Z7636,(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),(R Z5098 u78 78),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2027,Z6160,Z2027,Z2027⟩,⟨(R (R Z3017 u90 90) u106 106),Z6829,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4172 u78 78),Z7727,(R u65 Z434 65)⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨(R Z2237 u108 108),Z6440,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3198,(R Z6987 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z621 15),Z4750,Z7840,(R u15 Z621 15)⟩,⟨Z1510,Z5823,Z1510,Z1510⟩,⟨Z2504,Z6574,Z2504,Z2504⟩,⟨(R Z3316 u120 120),Z7120,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7397,(R u1 Z44 1)⟩,⟨Z950,Z4954,Z950,Z950⟩,⟨(R u102 Z1906 102),Z6076,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u86 Z2797 86),Z6712,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,(R Z7662 u108 108),(R Z268 u22 22)⟩,⟨(R u24 Z1187 24),(R Z5147 u78 78),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u100 Z2074 100),Z6267,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3062 127),Z6861,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4368,Z7755,(R u42 (R u26 Z478 26) 42)⟩,⟨(R u26 Z1405 26),Z5484,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2300,Z6482,Z2300,Z2300⟩,⟨Z3224,Z7020,Z3224,Z3224⟩⟩,⟨⟨Z693,Z4776,Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5865,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6610 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,(R Z7147 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R Z7480 u108 108),(R u65 Z115 65)⟩,⟨Z980,Z5004,Z980,Z980⟩,⟨(R u102 Z1963 102),Z6099,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z6742,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3980 u78 78),Z7683,(R u79 Z334 79)⟩,⟨Z1277,Z5216,Z1277,Z1277⟩,⟨(R u42 Z2137 42),Z6304,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3106,Z6883,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),Z4524,(R Z7788 u108 108),(R u79 Z550 79)⟩,⟨Z1437,Z5607,Z1437,Z1437⟩,⟨(R u42 Z2354 42),Z6519,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3249 127),Z7058,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4833,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5988,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6633 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R Z7166 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,Z7587,(R Z164 u36 36)⟩,⟨(R Z1045 u22 22),Z5052,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1990,Z6131,Z1990,Z1990⟩,⟨Z2961,Z6806,Z2961,Z2961⟩⟩,⟨⟨Z375,Z4072,(R Z7707 u108 108),Z375⟩,⟨(R u26 Z1307 26),Z5262,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u42 Z2153 42),Z6348,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3151 127),Z6929,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z591,Z4704,Z7822,Z591⟩,⟨Z1479,Z5694,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6547,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7102 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4878,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),Z6018,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2645,(R Z6656 u108 108),Z2645,Z2645⟩,⟨Z3553,(R Z7338 u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7377,(R u65 Z24 65)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z4917 u78 78),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6058,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u113 Z2732 113),Z6692,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,Z7641,(R u65 Z221 65)⟩,⟨(R u86 Z1122 86),(R Z5116 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u56 Z2038 56),Z6166,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u63 Z3024 63),(R Z6834 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,Z7731,(R u65 Z446 65)⟩,⟨Z1393,Z5443,Z1393,Z1393⟩,⟨(R u42 Z2243 42),Z6450,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3203,Z6991,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R Z4756 u78 78),(R Z7844 u108 108),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),Z5828,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2512 49),(R Z6584 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3320,Z7124,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,Z7433,(R u65 Z65 65)⟩,⟨Z961,Z4964,Z961,Z961⟩,⟨Z1923,(R Z6082 u108 108),Z1923,Z1923⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6724,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3875,(R Z7668 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨(R u56 (R u24 Z1192 24) 56),(R Z5170 u78 78),(R u56 (R u24 Z1192 24) 56),(R u56 (R u24 Z1192 24) 56)⟩,⟨(R u42 Z2090 42),Z6278,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3085,Z6867,Z3085,Z3085⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4448,(R Z7759 u108 108),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1409 26),Z5498,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2326,Z6492,Z2326,Z2326⟩,⟨Z3228,Z7025,Z3228,Z3228⟩⟩,⟨⟨Z697,Z4783,Z697,Z697⟩,⟨Z1629,Z5942,Z1629,Z1629⟩,⟨(R u49 Z2543 49),Z6616,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,Z7154,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7486,(R u65 Z126 65)⟩,⟨(R u82 Z998 82),Z5011,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1967 102),Z6110,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2912,Z6746,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4000,Z7687,(R u79 Z343 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5236,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2141 42),Z6314,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3115,Z6891,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),Z4548,Z7800,(R u79 Z557 79)⟩,⟨(R Z1441 u90 90),Z5639,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u42 Z2361 42),Z6528,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3253 127),Z7066,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4838,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5995,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6639,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z7170,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z175,Z3761,Z7611,Z175⟩,⟨(R u86 Z1052 86),(R Z5060 u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2004,Z6140,Z2004,Z2004⟩,⟨(R u26 Z2978 26),Z6817,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z392,Z4100,(R Z7713 u108 108),Z392⟩,⟨(R u26 (R Z1312 u18 18) 26),Z5267,(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨(R u42 Z2157 42),Z6407,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u127 Z3162 127),Z6959,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,Z4732,(R Z7826 u108 108),Z602⟩,⟨Z1490,Z5727,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6555,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z7106,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4889,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1800 100),Z6022,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2671 u36 36),Z6664,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3569,Z7343,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7383 u108 108),(R u65 Z32 65)⟩,⟨Z922,Z4924,Z922,Z922⟩,⟨(R Z1892 u38 38),Z6063,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6700,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7647 u108 108),(R u65 Z232 65)⟩,⟨Z1167,(R Z5134 u78 78),Z1167,Z1167⟩,⟨(R (R Z2052 u36 36) u38 38),Z6244,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),Z6838,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4240,Z7739,(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),Z5452,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2249,Z6458,Z2249,Z2249⟩,⟨Z3214,Z6999,Z3214,Z3214⟩⟩,⟨⟨(R Z669 u78 78),(R Z4763 u78 78),(R Z7848 u108 108),(R Z669 u78 78)⟩,⟨(R u86 Z1541 86),Z5834,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2526 113),Z6592,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z7130,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,Z7446,(R u65 Z70 65)⟩,⟨(R Z967 u81 81),Z4989,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1954 102),Z6088,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2847 127),Z6730,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3880,Z7672,(R u86 Z285 86)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5183 u78 78),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2122,Z6284,Z2122,Z2122⟩,⟨Z3092,Z6873,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z513 15),Z4468,Z7763,(R u15 Z513 15)⟩,⟨Z1413,Z5505,Z1413,Z1413⟩,⟨Z2343,Z6504,Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R Z7030 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4807,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),Z5966,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2549 49),Z6622,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R Z7158 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,Z7574,(R u65 Z130 65)⟩,⟨Z1005,Z5034,Z1005,Z1005⟩,⟨(R u102 Z1971 102),Z6122,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2943 113),Z6768,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z4008,Z7693,Z353⟩,⟨(R u26 Z1291 26),Z5246,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u42 Z2145 42),Z6328,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3121 u108 108),Z6897,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z580,Z4636,(R Z7809 u108 108),Z580⟩,⟨Z1445,Z5652,Z1445,Z1445⟩,⟨Z2377,Z6535,Z2377,Z2377⟩,⟨(R u127 Z3257 127),Z7080,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4848,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6003,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2622 113),Z6644,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,Z7305,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3765,Z7617,(R u100 Z183 100)⟩,⟨(R u86 Z1059 86),(R Z5069 u78 78),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2010,Z6148,Z2010,Z2010⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6821,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R Z402 u88 88),Z4116,Z7717,(R Z402 u88 88)⟩,⟨Z1343,Z5299,Z1343,Z1343⟩,⟨Z2191,Z6415,Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6971,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z612,Z4738,Z7831,Z612⟩,⟨Z1497,Z5739,Z1497,Z1497⟩,⟨Z2476,Z6560,Z2476,Z2476⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7111,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4894,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1848 100),Z6027,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2687 100),(R Z6674 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3578,Z7350,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40152 ok40152)
