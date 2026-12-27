import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s33925 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440943) (lf 8117369114535909539860) (lf 57349)) (node (lf 12953329821) (lf 7084369458605781860368) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745161) (lf 981890277923455040) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449731119) (lf 860288695843356722) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3277149) (lf 108856349261860) (lf 1138699)) (node (lf 11142328850567594819598) (lf 7600896313666168111132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113170) (lf 138546787385420) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104933028021) (lf 129755190755416) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 1044928579018358826) (lf 3422724115)) (node (lf 134152768102548) (lf 8043645202929371578414) (lf 134152768102548) (lf 134152768102548)) (node (lf 12839492374438441861196) (lf 122604674023432) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846119099) (lf 9002758780282980319240) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 105564055633984) (lf 990907372917112892) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9150512901047276126260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 1044916484390510612) (lf 16040911047) (lf 16040911047)) (node (lf 8657838145) (lf 8559955859918876213260) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335431) (lf 3522875) (lf 1062930883168141332) (lf 1335431)) (node (lf 3154436103) (lf 900799095412162576) (lf 3154436103) (lf 3154436103)) (node (lf 99740291233317385855918146) (lf 8855419045659984740416) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723052) (lf 1044936275599810616) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1155085) (lf 3342691) (lf 120952453791780) (lf 1155085)) (node (lf 131954281660560) (lf 8043681221830785957916) (lf 131954281660560) (lf 131954281660560)) (node (lf 47834326425623) (lf 9298140915524447191126) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 6124949611188743929864) (lf 7986667575) (lf 7986667575))) (node (node (lf 3557007381) (lf 837759151358033948) (lf 8560181060790966075442) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 9150512897748741242926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 860285394758287372) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 8560090965708674318344) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230797) (lf 10939531340) (lf 1044946171204403274) (lf 121506572230797)) (node (lf 532543) (lf 837769591349788726) (lf 532543) (lf 532543)) (node (lf 136905372803301) (lf 111057050353700) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326211) (lf 765688908372852748) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3424585) (lf 828753594659684388) (lf 1155205)) (node (lf 3825524745) (lf 1080943082923098128) (lf 3825524745) (lf 3825524745)) (node (lf 1495254456089550922) (lf 7896134315027861192776) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 7986913395) (lf 1004423676470984774) (lf 7986913395) (lf 7986913395))) (node (node (lf 702640716170477700) (lf 3539313) (lf 801731999043043366) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 981870487116922908) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901705) (lf 9298276037806919712880) (lf 8120901705) (lf 8120901705)) (node (lf 66528305946681) (lf 6789068426640514777096) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691175943) (lf 1080959579020197934) (lf 9003001997752602951730) (lf 3691175943)) (node (lf 8120639541) (lf 819754093328646196) (lf 8120639541) (lf 8120639541)) (node (lf 1876131) (lf 1044912086343999500) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 1044909887320457224) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 136350381572192) (lf 9003074085033454960744) (lf 221199)) (node (lf 1153027620231119008) (lf 7600923351756606799930) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 134148203995172) (lf 16846266603) (lf 16846266603)) (node (lf 3277077) (lf 8560199054298754662412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 97860561813540) (lf 13355901063)) (node (lf 15772016811) (lf 6862999529118679597084) (lf 15772016811) (lf 15772016811)) (node (lf 13893181585) (lf 981897974504865868) (lf 13893181585) (lf 13893181585)) (node (lf 9224480056519836713138) (lf 1099000918181838922) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 3391869) (lf 1044926379995103270) (lf 1187857)) (node (lf 31339638464533) (lf 8043591159733843034158) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 1004393985495842824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284664) (lf 945830694041714696) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573015638220111880) (lf 837769597188259894) (lf 990893079266000952) (lf 10330573015638220111880)) (node (lf 33539064487963) (lf 864790090944610356) (lf 33539064487963) (lf 33539064487963)) (node (lf 16443580645) (lf 860288693830090772) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 8560235080896750436360) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 7600842263873569800208) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 9298140900131284402234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 1004418176765280294) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473695) (lf 1062930883167944724) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548869) (lf 3227955) (lf 7453313349478921994260) (lf 548869)) (node (lf 303139) (lf 837748701971038224) (lf 303139) (lf 303139)) (node (lf 15638012103) (lf 1135012667535753280) (lf 15638012103) (lf 15638012103)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 3375457) (lf 120952453562404) (lf 5033385995)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 1728661) (lf 963883576398102606) (lf 1728661) (lf 1728661)) (node (lf 139104664461493) (lf 134155384815704) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 89619861962768) (lf 8560118010396182773810) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 9298023799943902789678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 1044957718224109576) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 7305676339897124077576) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944730714125) (lf 981890277923356707) (lf 134148203937852) (lf 15944730714125)) (node (lf 33539064504349) (lf 9298122882434240004148) (lf 33539064504349) (lf 33539064504349)) (node (lf 15503777959) (lf 1099000914557960212) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 76969840771084) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 729663413244969092) (lf 3375425) (lf 8117477200926966628372) (lf 729663413244969092)) (node (lf 56628003266567) (lf 981863889644388368) (lf 56628003266567) (lf 56628003266567)) (node (lf 129207314800843) (lf 1116998268757999680) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 12818513980) (lf 16175194349) (lf 16175194349))) (node (node (lf 42332338626565) (lf 3342697) (lf 1044956066809085988) (lf 42332338626565)) (node (lf 63225878470707) (lf 9298059818845317169180) (lf 63225878470707) (lf 63225878470707)) (node (lf 999917328870719638) (lf 9150666042126304673878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130743) (lf 7305541231908302716936) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925139) (lf 963859940924637212) (lf 8117477217419641045042) (lf 12147925139)) (node (lf 3825655861) (lf 9150548926545760272430) (lf 3825655861) (lf 3825655861)) (node (lf 12986944728738600517664) (lf 1004411577950584844) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224653533) (lf 7453313342881852227592) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 113260637192270) (lf 9003056054142271029322) (lf 121506572181645)) (node (lf 1581247) (lf 9150449851752004452406) (lf 1581247) (lf 1581247)) (node (lf 1117024664621465828) (lf 122609640030244) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457287) (lf 7453313345080875483148) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 91265370996772) (lf 2617319431)) (node (lf 7046897701) (lf 9298239956233342550032) (lf 7046897701) (lf 7046897701)) (node (lf 1695823) (lf 963880277863219272) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 1099000917913403462) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 3309941) (lf 828753596807315494) (lf 3154255887)) (node (lf 31339638579237) (lf 1080949679992864796) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 12818571352) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643491687329514818043960) (lf 666607517547266056) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 990893079265771576) (lf 14429642899)) (node (lf 991289) (lf 9297978767246163886132) (lf 991289) (lf 991289)) (node (lf 1990891) (lf 1098983321835044876) (lf 1990891) (lf 1990891)) (node (lf 909407) (lf 891787498916200456) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 6641530507245635469328) (lf 778255) (lf 778255)) (node (lf 1876169) (lf 9150449853951027707962) (lf 1876169) (lf 1876169)) (node (lf 16040943787) (lf 860285396503117862) (lf 16040943787) (lf 16040943787)) (node (lf 3408153) (lf 1044912086343942156) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1140924423) (lf 3342675) (lf 97862440861732) (lf 1140924423)) (node (lf 8633913991695749628042) (lf 8043591149838238384156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107815056) (lf 1135020364117164108) (lf 16107815056) (lf 16107815056)) (node (lf 112434676557187077582389300) (lf 990907373118521426) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784712) (lf 3539325) (lf 801734196187250730) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 9297969756748374245422) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956382669815962) (lf 74771019038728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 1062924286098178056) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030733832) (lf 981884785264377910) (lf 8560280143281303289912) (lf 10330573028833030733832)) (node (lf 32439015923739) (lf 900818886621462580) (lf 32439015923739) (lf 32439015923739)) (node (lf 2007269) (lf 1004411578487455764) (lf 2007269) (lf 2007269)) (node (lf 1958079) (lf 1062924286098604040) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 9297942718657935556624) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 9150666026733141884986) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 1004423674323501094) (lf 16175177963) (lf 16175177963)) (node (lf 3195173) (lf 747678906030800916) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 8707691946493453205524) (lf 286739)) (node (lf 1368227) (lf 864770298393133072) (lf 1368227) (lf 1368227)) (node (lf 1908937) (lf 9150512907644345892928) (lf 1908937) (lf 1908937)) (node (lf 16040714415) (lf 1004411580903374904) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3490145) (lf 108857557303332) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 7896071240443822080028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482261) (lf 9298140911126400680014) (lf 16443482261) (lf 16443482261)) (node (lf 2023543) (lf 1099000919389798492) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 89619862126608) (lf 97862440943666) (lf 12013723795)) (node (lf 101717107957911) (lf 963865983540887598) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944732) (lf 1098953083654496264) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366109) (lf 8560054936911655288840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 1099005860212703292) (lf 51129237020685)) (node (lf 68723839311925) (lf 9298140896832749518900) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584161893) (lf 105015306240036) (lf 7584161893) (lf 7584161893)) (node (lf 3187075) (lf 76971719819276) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 1044916484390453268) (lf 2483101701)) (node (lf 819750800901554310) (lf 1134986279256686608) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119860593516682) (lf 9298276011418640646208) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175177961) (lf 134155384815676) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797112474236461066) (lf 3309933) (lf 1099005860212703268) (lf 9887797112474236461066)) (node (lf 100617462112403) (lf 85768350040092) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348809) (lf 1117012562409160794) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 8117197971152999383048) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 810743601377476654) (lf 8117513246216660074546) (lf 12147925125)) (node (lf 66524816023607) (lf 1080959575597514798) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 945832893937762316) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 8560117987306438590472) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 117658683703382) (lf 1044956066809086040) (lf 990879889489084556)) (node (lf 1581121) (lf 1080963973643862070) (lf 1581121) (lf 1581121)) (node (lf 1117024664621449416) (lf 120959097602084) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326221) (lf 8707691942095406694412) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79187223900077411688054791) (lf 3490125) (lf 1098969576328445988) (lf 79187223900077411688054791)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 9150566955237920948296) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 111057050468426) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 3408249) (lf 9002839861568947552294) (lf 9731956871)) (node (lf 33538661834773) (lf 9298239962830412316700) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 666607515869544456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554745) (lf 9002677715489687502856) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870385950048390) (lf 864790095440904244) (lf 891813887195267128) (lf 963870385950048390)) (node (lf 136902151184565) (lf 837768493180338228) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 122605478903828) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 9002902895471056437256) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 702640713149677584) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 927843783054819386) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1004403883113906214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375389) (lf 9003056020057410568204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4899086345) (lf 3211609) (lf 101159096746020) (lf 4899086345)) (node (lf 15839084684) (lf 9297969746852769595420) (lf 15839084684) (lf 15839084684)) (node (lf 12470512453668972421186) (lf 1117010363385823308) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250566708) (lf 1044957723190165586) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731940489) (lf 3441023) (lf 828755795830571050) (lf 9731940489)) (node (lf 101716973740181) (lf 9297978763947629002798) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555816989) (lf 1004411577682149384) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 6789149491433807593480) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 9003056044246666379320) (lf 6107389979)) (node (lf 102816351084699) (lf 9150485879449511854132) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 945837291984273428) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 9003001974662858768392) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 7379508356586416799760) (lf 6509830173) (lf 6509830173)) (node (lf 963883583378350214) (lf 7896107289032050409536) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16980484325) (lf 1098983323579875366) (lf 16980484325) (lf 16980484325)) (node (lf 3326245) (lf 6789167512429386874900) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 945837291111677972) (lf 1204357)) (node (lf 6778429477) (lf 864770299735310352) (lf 6778429477) (lf 6778429477)) (node (lf 1663051) (lf 8855401031261475225664) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 101161445818424) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 3195235) (lf 990902974870536228) (lf 11476885643)) (node (lf 12953444497) (lf 9150449837458353291292) (lf 12953444497) (lf 12953444497)) (node (lf 48934106587207) (lf 9150666037728258162766) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 1099005860212703327) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 783715955829489692) (lf 1098976173398392882) (lf 1220629)) (node (lf 135801968418983) (lf 1116988373153185838) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 1004384090159480844) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 7453286321284087955464) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 109962102308936) (lf 1098987168514900038) (lf 85837127663781805736280084)) (node (lf 11658900736126696767540) (lf 9150666023434607001652) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8121032777) (lf 14965768228) (lf 8121032777) (lf 8121032777)) (node (lf 3260675) (lf 1098955282677268492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 8707908119275567382548) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 9150548910053085855760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625469003) (lf 109957605851208) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952553) (lf 1004418178912763974) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537246859) (lf 3441009) (lf 7453250308979743342630) (lf 10537246859)) (node (lf 102816619585683) (lf 9298086840443081441308) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901719) (lf 9298276025712291807322) (lf 8120901719) (lf 8120901719)) (node (lf 70926621122665) (lf 666607514057605128) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 188423) (lf 95668450983982) (lf 1044932977064869938) (lf 188423)) (node (lf 4362543157) (lf 9298239972726016966702) (lf 4362543157) (lf 4362543157)) (node (lf 106994141370981130044981282) (lf 122604942458892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 909801896486076424) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 119857706958938) (lf 1099005860212703320) (lf 270359)) (node (lf 11806492703664705601568) (lf 9150666024534118629430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960523) (lf 127550328922148) (lf 7449960523) (lf 7449960523)) (node (lf 3457297) (lf 1098955282677465100) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 909820588183601188) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 8855220867485170778140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 1135017065582428232) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 1044946171204460618) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 3539321) (lf 1044926379994873894) (lf 11745222791)) (node (lf 64324987412501) (lf 7379508373079091216430) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 105012487553032) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 828737101985251336) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972860937) (lf 98966986031156) (lf 8707773031077955321912) (lf 5972860937)) (node (lf 136352328261814) (lf 864790089602433076) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852630117) (lf 765693306889125908) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 8560199052099731406856) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 6641611572038928285712) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 1116994970222952506) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792478797) (lf 909818390569893926) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490077) (lf 81367887282196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900799099506311300) (lf 3391835) (lf 990893079265738788) (lf 900799099506311300)) (node (lf 61026049810447) (lf 9150404801462079504412) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698602707) (lf 1117012562409111628) (lf 14698602707) (lf 14698602707)) (node (lf 139104664576181) (lf 120952655151192) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805715081) (lf 10939367491) (lf 909820589123387434) (lf 10805715081)) (node (lf 101167217918100) (lf 7379562416274619760686) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725987057741) (lf 945830694914506760) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 747672310840082440) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 102265520914490) (lf 111056580591676) (lf 14698127515)) (node (lf 855786745484361882) (lf 1080962874132234292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040927463) (lf 122605479329812) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 666609713080860684) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346513) (lf 810727104206766096) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 1004411579963850794) (lf 7584211047) (lf 7584211047)) (node (lf 3260715) (lf 7305712375291212873748) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 8560090972305744085012) (lf 90117)) (node (lf 12953329809) (lf 8855256889685120040976) (lf 12953329809) (lf 12953329809)) (node (lf 12101532535098123534344) (lf 105559559340096) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175194347) (lf 1004411580500721714) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3293533) (lf 111055640952868) (lf 2885787659)) (node (lf 11745452199) (lf 837755299040804892) (lf 11745452199) (lf 11745452199)) (node (lf 1810643) (lf 1117024657037197388) (lf 1810643) (lf 1810643)) (node (lf 16712114405) (lf 129749620613208) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 828760191998033970) (lf 5570207763)) (node (lf 1499191) (lf 864786792409727022) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406604316) (lf 990866691188293640) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9298289549712696230074) (lf 6567806576947399835656) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 105558217089088) (lf 1044950569250865212) (lf 14698373275)) (node (lf 35738222026805) (lf 963869282746941492) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911015) (lf 1044957719029415956) (lf 16040911015) (lf 16040911015)) (node (lf 17249050873) (lf 747674506507878412) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3277117) (lf 1098959680723976212) (lf 1204363)) (node (lf 6912598055) (lf 900799096754339856) (lf 6912598055) (lf 6912598055)) (node (lf 99739700883462732043010058) (lf 9150566950839874437184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723048) (lf 1099000916973879352) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944059559947) (lf 3539303) (lf 127550328864804) (lf 15944059559947)) (node (lf 1466419) (lf 900805693824106524) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1080981565830070358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 6567671468958578475016) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836931262867980292) (lf 864780749122306076) (lf 9002902918560800620594) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 9298086850338686091310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 70925010313305) (lf 828739303625916428) (lf 70925010313305) (lf 70925010313305)) (node (lf 139105067245789) (lf 8707664918298619166728) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 131952334995532) (lf 1098989367538155594) (lf 88521223348365)) (node (lf 516155) (lf 864791189114060854) (lf 516155) (lf 516155)) (node (lf 136904835899593) (lf 122609103093796) (lf 136904835899593) (lf 136904835899593)) (node (lf 3416479) (lf 801717703512834060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1220741) (lf 3457353) (lf 91263491948580) (lf 1220741)) (node (lf 7046897703) (lf 1116971880478933008) (lf 7046897703) (lf 7046897703)) (node (lf 1495245658989871116) (lf 9150512912042392404040) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 8255348851) (lf 1044943972181205062) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 3178869) (lf 8560090982201348735014) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8855419025868775440412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498056) (lf 122606687084582) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66527500640313) (lf 666607515668217864) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838659591) (lf 1116988373152940067) (lf 9003056040948131495986) (lf 5838659591)) (node (lf 532537) (lf 8043600170231632674868) (lf 532537) (lf 532537)) (node (lf 1925351) (lf 1044957718492545036) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 1062924286098374664) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 138549404860512) (lf 188431) (lf 188431)) (node (lf 581699) (lf 8043645209526441345082) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 134155384815652) (lf 15906726091) (lf 15906726091)) (node (lf 3293461) (lf 945832893468000268) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 891810587452260388) (lf 13356032135)) (node (lf 12550758539) (lf 7084360458003596869660) (lf 12550758539) (lf 12550758539)) (node (lf 16107815112) (lf 113256140750924) (lf 16107815112) (lf 16107815112)) (node (lf 2007157) (lf 115461539430482) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 8560280133385698639910) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 810743596881182766) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191345281055680184474) (lf 1004396184519131144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1121531563521933496) (lf 74772696563720) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330573028833030750228) (lf 864791194952532022) (lf 1044936275599753272) (lf 10330573028833030750228)) (node (lf 67624059232307) (lf 8855301945472603127860) (lf 67624059232307) (lf 67624059232307)) (node (lf 1908965) (lf 828743701672427540) (lf 1908965) (lf 1908965)) (node (lf 2023647) (lf 8707809033486695284744) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 783705506442493968) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 1080966172667281466) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429734148749317144652) (lf 105014501244966) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490079) (lf 1098959680723779604) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 90119) (lf 3277107) (lf 828743701202665492) (lf 90119)) (node (lf 319523) (lf 8855274904083629555728) (lf 319523) (lf 319523)) (node (lf 13490512009) (lf 7896134310629814681664) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 1062972119552196658) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 3408225) (lf 127550328635428) (lf 5033517067)) (node (lf 16040452263) (lf 7379562406379015110684) (lf 16040452263) (lf 16040452263)) (node (lf 16443400341) (lf 9150548944137946316878) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 1044956066809110620) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094675) (lf 927831143100301328) (lf 8707691962986127622194) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 900815588086579246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 1062924286098661384) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558077) (lf 7453250292487068925960) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 18143888187405) (lf 981890282822516800) (lf 1044956066809086012) (lf 18143888187405)) (node (lf 68723570860085) (lf 981883681256456244) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266164902) (lf 105014500835364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018049) (lf 891789696731217932) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3408193) (lf 8560199058696801173524) (lf 1089541)) (node (lf 100617059360903) (lf 79171280273424) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1135012667535917120) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 120952655151164) (lf 16175194345) (lf 16175194345))) (node (node (lf 42333143965709) (lf 3178861) (lf 1062970465587003428) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 927827290380402716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 9298239994716249522262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 7453115184498247565320) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 89620667432988) (lf 8560199075189475590194) (lf 99516339626117)) (node (lf 3825655861) (lf 9298122879135705120814) (lf 3825655861) (lf 3825655861)) (node (lf 106390194929471084095537184) (lf 909804096918732812) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527069) (lf 7748461248061741924360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 720662262378037388) (lf 1080977167783411747) (lf 1044950569250914386) (lf 720662262378037388)) (node (lf 1564859) (lf 9298023804341949300790) (lf 1564859) (lf 1564859)) (node (lf 1080992019110461640) (lf 12818513956) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178765) (lf 828739303156154380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 990883183660941348) (lf 4764803079)) (node (lf 7046733833) (lf 6641611578635998052380) (lf 7046733833) (lf 7046733833)) (node (lf 61028197556295) (lf 9150548940839411433544) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 945866978798223434) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 3342709) (lf 8117396146029278461990) (lf 5301739535)) (node (lf 31339638579221) (lf 1116978477548699676) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398212635) (lf 860264503768612872) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445145505848) (lf 8117233999950018412552) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159239) (lf 819754099167117364) (lf 1044936275599523896) (lf 12282159239)) (node (lf 106115288719541) (lf 7084387492795500675124) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925283) (lf 1099000914021089292) (lf 1925283) (lf 1925283)) (node (lf 909375) (lf 8117459179931387346952) (lf 909375) (lf 909375))) (node (node (lf 86441664369572614215221262) (lf 6862891436130552741904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646725) (lf 9298023806540972556346) (lf 1646725) (lf 1646725)) (node (lf 16846250187) (lf 801731999512805414) (lf 16846250187) (lf 16846250187)) (node (lf 3424537) (lf 1098955282677694476) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899020807) (lf 3359063) (lf 990889780730806308) (lf 4899020807)) (node (lf 1400973) (lf 810733701276532764) (lf 1400973) (lf 1400973)) (node (lf 16107765904) (lf 981902372551442508) (lf 16107765904) (lf 16107765904)) (node (lf 13724936103172250681396) (lf 1004423677276291154) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1224996691971768328) (lf 3359103) (lf 7453286339975785627690) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 819750794793762862) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810525) (lf 105012487749640) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 1098953083654012936) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 100066497658934) (lf 8707854095871248138296) (lf 1269787)) (node (lf 67623924949035) (lf 7896107282434980642868) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 909808494965243924) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 1098953083654438920) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270365) (lf 6715425569931664982032) (lf 270365) (lf 270365)) (node (lf 118210990497927) (lf 9298239979323086733370) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 1044940128051331110) (lf 16980484331) (lf 16980484331)) (node (lf 3227941) (lf 7453232284685629177876) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 9002839851673342902292) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7600923328666862616592) (lf 1400995) (lf 1400995)) (node (lf 1646729) (lf 9298086860234290741312) (lf 1646729) (lf 1646729)) (node (lf 8855513644349823500462) (lf 945860937456959544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 3514795) (lf 1044943972181000228) (lf 13624254603)) (node (lf 1581231) (lf 8043645193033766928412) (lf 1581231) (lf 1581231)) (node (lf 2007189) (lf 1080977167783559246) (lf 2007189) (lf 2007189)) (node (lf 8121147507) (lf 1062977062656868447) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 1080953530431176720) (lf 990889780730888242) (lf 12013756563)) (node (lf 135802102669491) (lf 981880382318805038) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 1099000913752653832) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 8707628889501600137224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 1116998271643877440) (lf 8560199086184591867974) (lf 51131384569877)) (node (lf 68723839311901) (lf 1080962874132398132) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642313) (lf 105015708942372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 990868890009763852) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1098959680724205588) (lf 1409392645)) (node (lf 1035927981531652258) (lf 8855364976076177129488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128656686538890) (lf 927851479636213832) (lf 128656686538890) (lf 128656686538890)) (node (lf 17248952557) (lf 909835982755938374) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887797112474035109892) (lf 3342701) (lf 1099008059235991588) (lf 9887797112474035109892)) (node (lf 133602945179827) (lf 1080949679992700956) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769431) (lf 1135026961187078234) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 8559919828922833928200) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 819750800632234030) (lf 8560235103986494619698) (lf 810733704834072708)) (node (lf 466999) (lf 1116988373153349678) (lf 466999) (lf 466999)) (node (lf 942181) (lf 1004418175020449804) (lf 942181) (lf 942181)) (node (lf 1153060609606910172) (lf 8707691939896383438856) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990878240020267148) (lf 1080981569252753494) (lf 1062970465587003480) (lf 990878240020267148)) (node (lf 11806208975238779568160) (lf 1116992771199696950) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 120952655151140) (lf 1925227) (lf 1925227)) (node (lf 3375377) (lf 9002839847275296391180) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3539277) (lf 801734195516096548) (lf 9597689991)) (node (lf 32438747488267) (lf 783712102170083356) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893198023) (lf 9298140907827865796680) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 122609103208522) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 3424633) (lf 909818389160493094) (lf 13892722831)) (node (lf 64325524299827) (lf 9298275991627431346204) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 860268901815189512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 747672307484622856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5972877333) (lf 864790088998453300) (lf 909828285704781880) (lf 5972877333)) (node (lf 105565532897460) (lf 8855274923874838855732) (lf 105565532897460) (lf 105565532897460)) (node (lf 7315726437) (lf 860278798225293332) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 7748542312855034740744) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 8855139796094808195088) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 963872580610654266) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 105014501015590) (lf 1941613) (lf 1941613)) (node (lf 3391773) (lf 747678904554389524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 598025) (lf 3227993) (lf 891813885987192868) (lf 598025)) (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 1135024762163740748) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028083) (lf 1062972121699680338) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940489) (lf 3473791) (lf 909820588183748650) (lf 9731940489)) (node (lf 134702591025331) (lf 7084387489496965791790) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605901) (lf 909801897895477256) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 747672308961034248) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 864793393975787578) (lf 9003074058645175894072) (lf 10537361555)) (node (lf 138001260109995) (lf 963869282075770932) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 1004418175557320724) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 8707908112678497615880) (lf 8658067553) (lf 8658067553))) (node (node (lf 270353) (lf 810727102864588816) (lf 270353) (lf 270353)) (node (lf 1035941177416278150) (lf 8043681241621995257920) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1135039063399416036) (lf 1098969576328912934) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375401) (lf 7453250299084138692628) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 81369766526996) (lf 1335429)) (node (lf 10773348927598900822020) (lf 8855301925681393827856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50033081294923) (lf 9150548936441364922432) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242088) (lf 122607895248952) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 3228003) (lf 1044946171204288548) (lf 13624369291)) (node (lf 1581201) (lf 9298023790048298139676) (lf 1581201) (lf 1581201)) (node (lf 65426915254343) (lf 9298239990318203011150) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896951) (lf 1099008066416705644) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946329107) (lf 783712101566103580) (lf 7748524321546269409330) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 1135002771931103278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 76972189581324) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 7748434226463977652232) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280076) (lf 1117002669690388552) (lf 8560280150977884684358) (lf 85837127663781805736280076)) (node (lf 11658900734477227950108) (lf 9298239976024551850036) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 108807751488355205487820872) (lf 108864469516324) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3285391) (lf 747674507984289804) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 9003056024455457079316) (lf 10000343173)) (node (lf 3825524773) (lf 981863890047156240) (lf 3825524773) (lf 3825524773)) (node (lf 51132458688525) (lf 1080973869248512072) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974505) (lf 108858027212870) (lf 1974505) (lf 1974505))) (node (node (lf 86321394720901) (lf 3457393) (lf 8560054953404329705510) (lf 86321394720901)) (node (lf 6863008549520194945170) (lf 8043744272225569259548) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769417) (lf 1117024657037197408) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926621122649) (lf 6124985639985762959368) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 450583) (lf 963865988708352046) (lf 1098976173398622258) (lf 450583)) (node (lf 4362543157) (lf 9298276001523035996206) (lf 4362543157) (lf 4362543157)) (node (lf 1892581) (lf 990868890211549196) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 945830694041911304) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 1080983768276009050) (lf 1099008059235991640) (lf 270351)) (node (lf 11806492703664705568800) (lf 9298239977124063477814) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266891) (lf 129749620613156) (lf 8255266891) (lf 8255266891)) (node (lf 3490065) (lf 891789697939456012) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 93464394285092) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 9150368772665060474908) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893165199) (lf 9298239987019668127816) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 1044957722653294666) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 3187075) (lf 1062940778772791334) (lf 13892706439)) (node (lf 33538930286629) (lf 810743595539005486) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139035) (lf 74773166325768) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956185273) (lf 74770817515528) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5973155861) (lf 98962489499700) (lf 9002920936257845018680) (lf 5973155861)) (node (lf 136352328261812) (lf 7600923348458071916596) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315693605) (lf 1004396185324437524) (lf 7315693605) (lf 7315693605)) (node (lf 2056431) (lf 8707773004689676255240) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 6715398548333900709904) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 1135009369000869946) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722662989) (lf 1004413778718703654) (lf 62129722662989) (lf 62129722662989)) (node (lf 3522845) (lf 891794094777729044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 109960357789828) (lf 3490139) (lf 1044936275599491108) (lf 109960357789828)) (node (lf 11142112669538808283150) (lf 7084387479601361141788) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 1135026961187029068) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 122610311200856) (lf 16443662517) (lf 16443662517))) (node (node (lf 1187977) (lf 10939531331) (lf 8560199070791429079082) (lf 1187977)) (node (lf 134152768102578) (lf 864786791067549742) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555702301) (lf 1004418174752014344) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 8117315064743311228936) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 1044946171204288572) (lf 12550627475)) (node (lf 1126004372998078634) (lf 1116991671688069172) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577798375) (lf 990873288258060308) (lf 16577798375) (lf 16577798375)) (node (lf 8658034753) (lf 6789068428839538032652) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830161) (lf 8855247882485865283600) (lf 6509830161) (lf 6509830161)) (node (lf 57730333745223) (lf 9298059838636526469184) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211023) (lf 909820589593149482) (lf 7584211023) (lf 7584211023)) (node (lf 3309867) (lf 7453286327881157722132) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 9002812830075578630164) (lf 155653)) (node (lf 105563922071696) (lf 7084387473004291375120) (lf 105563922071696) (lf 105563922071696)) (node (lf 1477237858288345096) (lf 1080969471202000960) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 16175194343) (lf 105015306551346) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3342685) (lf 115454224334884) (lf 5033271307)) (node (lf 11745452175) (lf 8855274910680699322396) (lf 11745452175) (lf 11745452175)) (node (lf 16443482323) (lf 1135039055815114828) (lf 16443482323) (lf 16443482323)) (node (lf 16712114357) (lf 129757338239064) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570256915) (lf 837759150552727568) (lf 7453313365971596410930) (lf 5570256915)) (node (lf 65424767508531) (lf 8855301942174068244526) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839492374438441861148) (lf 1004423672310235144) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 6789167505832317108232) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 927847087293972544) (lf 120952453791804) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 8855401024664405458996) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 1062930883168428052) (lf 16577781959) (lf 16577781959)) (node (lf 17249050865) (lf 801717702841630732) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3326269) (lf 8560181044298291658772) (lf 1335435)) (node (lf 30239724199943) (lf 9298059812248247402512) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 9298140903429819285568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200706664) (lf 122608834625596) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42332338626571) (lf 3178857) (lf 129749620555812) (lf 42332338626571)) (node (lf 32439284441139) (lf 8855337961075482624028) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 1117010363385905238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 6789032397843495747592) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 864776894858919964) (lf 7748542335944778924082) (lf 99516339626131)) (node (lf 1515577) (lf 963865984212058158) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 891817738975625228) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105067180253) (lf 9002812823478508863496) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 136350381572172) (lf 8560280153176907939914) (lf 121506840682645)) (node (lf 516151) (lf 8043645207327418089526) (lf 516151) (lf 516151)) (node (lf 136905372803273) (lf 115461539381284) (lf 136905372803273) (lf 136905372803273)) (node (lf 3482023) (lf 801717705391882252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3162443) (lf 909818389160312868) (lf 1105927)) (node (lf 7046750217) (lf 1134986279256850448) (lf 7046750217) (lf 7046750217)) (node (lf 12249124504285601153036) (lf 9298086864632337252424) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679251) (lf 1062958370959122502) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 3228021) (lf 9002812839971183280166) (lf 1140973579)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 105014501302310) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 7305577260705321746440) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 1116988376039227438) (lf 909828284765143096) (lf 5838921751)) (node (lf 8120705081) (lf 819754094670823476) (lf 8120705081) (lf 8120705081)) (node (lf 1990887) (lf 1062926485121916940) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 1098953083654209544) (lf 974959) (lf 974959))) (node (node (lf 516119) (lf 1117024659922944112) (lf 516119) (lf 516119)) (node (lf 614467) (lf 864793389479493690) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 860280998456541222) (lf 15906726059) (lf 15906726059)) (node (lf 3326229) (lf 8560235083095773691916) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 909824986230177828) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 7379508363183486566428) (lf 15772115115) (lf 15772115115)) (node (lf 13826064528) (lf 1080977167783411788) (lf 13826064528) (lf 13826064528)) (node (lf 68727597867061) (lf 115455096979538) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224988445433233416) (lf 3441021) (lf 8707908129171172032550) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 8855247898978539700270) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 860285394489851912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 990866690986508296) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330573028832359645192) (lf 100066497495094) (lf 1062950674377670712) (lf 10330573028832359645192)) (node (lf 33539064422427) (lf 9150449850652492824628) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443613413) (lf 122605479100436) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 990866690986934280) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 8855220860888101011472) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 1116994970223116346) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788191944845590604) (lf 122606687289382) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3522847) (lf 6567788569145960087572) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 8117396136133673811988) (lf 155655)) (node (lf 352291) (lf 9297996761853464100880) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 927847082797678656) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 101161445589048) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3440993) (lf 129749620326436) (lf 9597722763)) (node (lf 96218744414351) (lf 864776895462899740) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007261) (lf 9298122896727891165262) (lf 2007261) (lf 2007261)) (node (lf 16443547829) (lf 1044957723861254236) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 963859940119330832) (lf 9002839868166017318962) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 900815589428756526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 1062972116733624328) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 765686709349597192) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537319477261) (lf 981890277923381312) (lf 1098999263142838332) (lf 33537319477261)) (node (lf 68723570860061) (lf 8855419039062914973748) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 122606686879780) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281792) (lf 909804095509135372) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 872488965) (lf 3440961) (lf 8560235087493820203028) (lf 872488965)) (node (lf 127005875364007) (lf 1080943082922934288) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768011) (lf 9150666030031676768320) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974511) (lf 122610311200828) (lf 1974511) (lf 1974511))) (node (node (lf 9887580933094851559428) (lf 3244397) (lf 1098999263142838308) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 963856087936237596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 9298276023513268551766) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 7748263089678137262088) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 1080953531236483100) (lf 9002920932959310135346) (lf 10537312389)) (node (lf 4362543159) (lf 9150566940944269787182) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695200) (lf 1004413776973873164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 828737104132898824) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117288054694580748428) (lf 1080977167783411779) (lf 8560280157574954451026) (lf 8117288054694580748428)) (node (lf 1564855) (lf 981884780365316150) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425608) (lf 6376063012) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244301) (lf 8117396131735627300876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 1044926379994693668) (lf 4764852231)) (node (lf 7046897673) (lf 6715398554930970476572) (lf 7046897673) (lf 7046897673)) (node (lf 43435743043599) (lf 9298122893429356281928) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332435) (lf 1004418179181199434) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154239495) (lf 3252619) (lf 8560118003799113007142) (lf 3154239495)) (node (lf 64325255864371) (lf 1134992876326617116) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033349713947) (lf 630578720997998600) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955257345633878072) (lf 8559955857719852957704) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642887) (lf 837768497676632116) (lf 1062950674377441336) (lf 14429642887)) (node (lf 136901614297269) (lf 7379535397975390371892) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990819) (lf 105013292859412) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 8560181037701221892104) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 7084252365015470014480) (lf 1319067) (lf 1319067)) (node (lf 1876101) (lf 900822185156345914) (lf 1876101) (lf 1876101)) (node (lf 16846250155) (lf 1004400584578973734) (lf 16846250155) (lf 16846250155)) (node (lf 3473689) (lf 8560280119092047478796) (lf 3473689) (lf 3473689)))) (node (node (node (lf 139273) (lf 3424599) (lf 1044932977064558628) (lf 139273)) (node (lf 1941675) (lf 8855247889082935050268) (lf 1941675) (lf 1941675)) (node (lf 1728595) (lf 117654187327564) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316468) (lf 1044950575089516626) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956877) (lf 3383707) (lf 828755793951522858) (lf 9731956877)) (node (lf 64324987297813) (lf 819750796135940142) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555817037) (lf 74773166522376) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615675) (lf 6272640657369000624136) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 1080963977066709046) (lf 9003002001051137835064) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 900818887963639860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449944167) (lf 1004413777510744084) (lf 7449944167) (lf 7449944167)) (node (lf 2105473) (lf 8560280116893024223240) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 6862999522521609830416) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 9298276008120105762874) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 1062954526560845862) (lf 16175177957) (lf 16175177957)) (node (lf 3260709) (lf 8560036929110215540756) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 891794094777925652) (lf 1106053)) (node (lf 1466531) (lf 7896071233846752313360) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 8043744292016778559552) (lf 15638012041) (lf 15638012041)) (node (lf 1974385) (lf 101160975851576) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3539297) (lf 1098987168514752548) (lf 11476787339)) (node (lf 1433745) (lf 864776896805077020) (lf 1433745) (lf 1433745)) (node (lf 134155184259220) (lf 1117005965339394126) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147495) (lf 1062977070374420584) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 1116982327450206224) (lf 1044932977064640562) (lf 14161436819)) (node (lf 101717107859607) (lf 95663954690094) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 860268902083624972) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 801715504489578504) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 1135012670153392192) (lf 8560235114981610897478) (lf 51131384569869)) (node (lf 68723570810909) (lf 1116991671688233012) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121098345) (lf 101161445556260) (lf 8121098345) (lf 8121098345)) (node (lf 3227907) (lf 1044912086343516172) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8560280123490093989908) (lf 2483134469)) (node (lf 1035923583015338118) (lf 963849491537641488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128657491845258) (lf 963880277192048712) (lf 128657491845258) (lf 128657491845258)) (node (lf 17248952557) (lf 1004413780866187334) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887797112474236461060) (lf 3285391) (lf 6567806593440074252326) (lf 9887797112474236461060)) (node (lf 102816485367955) (lf 1116978477548535836) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510288983) (lf 9150666044325327929434) (lf 6510288983) (lf 6510288983)) (node (lf 9150697582724241866934) (lf 8707493781512778776584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 837765199141748782) (lf 9002956961756329164850) (lf 1237015)) (node (lf 8120639543) (lf 1135002771931267118) (lf 8120639543) (lf 8120639543)) (node (lf 942183) (lf 105012756414476) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 9002839845076273135624) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489035404) (lf 1117010366271782998) (lf 1098999263142838360) (lf 990879889489035404)) (node (lf 11806492703664705601592) (lf 1135007169977614390) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 122610311200804) (lf 7315742795) (lf 7315742795)) (node (lf 3408145) (lf 76971720015884) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 828755793682972708) (lf 10134560903)) (node (lf 58827831894059) (lf 7600842270470639566876) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1080973869248675912) (lf 16040714443) (lf 16040714443)) (node (lf 16846332147) (lf 990902975072010314) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 3449251) (lf 945847186716327974) (lf 11745222795)) (node (lf 29140480991253) (lf 6715425586424339398702) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 666607518017028104) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 765686706262540296) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2214764553) (lf 98966985867316) (lf 8117477220718175928376) (lf 2214764553)) (node (lf 1116998273120780468) (lf 9297996781644673400884) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852597349) (lf 747678908379611156) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 909801897425715208) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 9150287701274697891856) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 102261024456762) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 1004411579695415334) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440925) (lf 801722100888141844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79174032212100) (lf 3277145) (lf 909828284765110308) (lf 79174032212100)) (node (lf 25841409253391) (lf 7084369465202851627036) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 119853210615884) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 1099000918718709842) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805715085) (lf 3506559) (lf 1044928579018129450) (lf 10805715085)) (node (lf 134702322573461) (lf 837765193303277614) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398229021) (lf 1004413776705437704) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 7305658325498614562824) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 102265520750650) (lf 990900775847247932) (lf 10537361547)) (node (lf 138001260109979) (lf 981883680853688372) (lf 138001260109979) (lf 138001260109979)) (node (lf 6912794663) (lf 105013293285396) (lf 6912794663) (lf 6912794663)) (node (lf 8658067521) (lf 9003056017858387312648) (lf 8658067521) (lf 8658067521))) (node (node (lf 532513) (lf 7896017190651223769104) (lf 532513) (lf 532513)) (node (lf 1035945575462789254) (lf 900825485033406528) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1957999) (lf 1099000915765919782) (lf 1957999) (lf 1957999)) (node (lf 3162411) (lf 6789203541226405904404) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 990873288056471572) (lf 1138823)) (node (lf 1368103) (lf 9150449830861283524624) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 9298122889031309770816) (lf 58829979623499) (lf 58829979623499)) (node (lf 13577380161132323242088) (lf 990893079467360312) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3260771) (lf 1098989367538040868) (lf 13624500363)) (node (lf 1974465) (lf 900805692481929244) (lf 1974465) (lf 1974465)) (node (lf 48934106488855) (lf 981902372954128470) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 5460866824533992112136) (lf 7986798679) (lf 7986798679))) (node (node (lf 3556941843) (lf 810737553593761820) (lf 891810588660383794) (lf 3556941843)) (node (lf 9076653869361651925158) (lf 927837187193028654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 860278797688422412) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 801715506368626696) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 117658683621452) (lf 9003056051943247773766) (lf 86322065875085)) (node (lf 11658900736126696718364) (lf 9298276004821570879540) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 136905372803303) (lf 108858027065380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293443) (lf 8560036924712169029644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3293511) (lf 765703198936973348) (lf 1122437)) (node (lf 2617548809) (lf 8855419019271705673744) (lf 2617548809) (lf 2617548809)) (node (lf 59928551710733) (lf 1117002666804346952) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105585) (lf 122608834773062) (lf 2105585) (lf 2105585))) (node (node (lf 10537279629) (lf 3482023) (lf 801731997163995174) (lf 10537279629)) (node (lf 8929061901273753084066) (lf 963856088607408156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510288969) (lf 1135039055815114848) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077785) (lf 6272559592575707807752) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 712727) (lf 981880387217866798) (lf 8560280139982768406578) (lf 712727)) (node (lf 466997) (lf 6863008549512073887796) (lf 466997) (lf 466997)) (node (lf 1925349) (lf 1004423672578670604) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 74772696760328) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 1117012565295038554) (lf 8707908158857985982556) (lf 778273)) (node (lf 12953526433) (lf 7379562422871689527354) (lf 12953526433) (lf 12953526433)) (node (lf 7181262891) (lf 129757338239012) (lf 7181262891) (lf 7181262891)) (node (lf 3522833) (lf 8560181039900245147660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 1044928579017981988) (lf 13355835527)) (node (lf 12550791339) (lf 9297942725255005323292) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 9298276015816687157320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1062960569982378058) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 3219847) (lf 1098969576328626214) (lf 13892968591)) (node (lf 33538930286613) (lf 7600869301964008489006) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410684874907) (lf 122604673597448) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284712) (lf 891787497707962376) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5973155849) (lf 1080962877555081268) (lf 945857082723811384) (lf 5973155849)) (node (lf 1531963) (lf 7896071253637961613364) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 801722103908155412) (lf 7852564517) (lf 7852564517)) (node (lf 2056415) (lf 9002920909869565952008) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 7084333429808762830864) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 9298086856935755857978) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930637) (lf 945860936248999974) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359007) (lf 81369766330388) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109960827576454) (lf 3178845) (lf 1062950674377408548) (lf 109960827576454)) (node (lf 11142328850567594852390) (lf 7379535384781250838556) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 131948912312396) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028069) (lf 127550328922200) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319057) (lf 734172510832263184) (lf 9002920928561263624234) (lf 1319057)) (node (lf 1098979476296319124) (lf 7600923345159537033262) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 74772696784904) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 8560036922513145774088) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 1116994973108994106) (lf 1098989367538040892) (lf 14698111123)) (node (lf 1126004372998078618) (lf 1135006070465986612) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638257863) (lf 1004423673115541524) (lf 15638257863) (lf 15638257863)) (node (lf 8657969249) (lf 666609714691473420) (lf 8657969249) (lf 8657969249))) (node (node (lf 6510092321) (lf 9150395787665754980368) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964745) (lf 927847081589702720) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584210991) (lf 105014769680426) (lf 7584210991) (lf 7584210991)) (node (lf 3326251) (lf 7748434233061047418900) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3162419) (lf 828743699323617300) (lf 286725)) (node (lf 1335331) (lf 837748700628860944) (lf 1335331) (lf 1335331)) (node (lf 1646791) (lf 1116998268757835840) (lf 1646791) (lf 1646791)) (node (lf 16175194319) (lf 122607492595762) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033287691) (lf 3318163) (lf 5906071588) (lf 5033287691)) (node (lf 16040452267) (lf 9150422815860589019164) (lf 16040452267) (lf 16040452267)) (node (lf 2007251) (lf 1135043453861691468) (lf 2007251) (lf 2007251)) (node (lf 16980549861) (lf 134153237332056) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 828760193877082162) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 9150449847353957941294) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 105181121531399715726917660) (lf 1044909887320743944) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727732084845) (lf 765686707470549000) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 963875884313002048) (lf 127550328864828) (lf 1286173)) (node (lf 68723839311931) (lf 9150548929844295155764) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 1062972117538930708) (lf 16577781927) (lf 16577781927)) (node (lf 17249050817) (lf 828739301008506892) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3350935) (lf 9002902902068126203924) (lf 1335443)) (node (lf 56628540203047) (lf 963849490866470928) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233316286277107722) (lf 1080969471202164800) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192107241) (lf 111057050353724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42333143932939) (lf 3211625) (lf 134148203937828) (lf 42333143932939)) (node (lf 32439284424723) (lf 9150485866255372320796) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951430) (lf 1135024762163822678) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130775) (lf 630578718649188360) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 89620667269148) (lf 909824987169898546) (lf 10537312403)) (node (lf 35737953558581) (lf 8855401021365870575662) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695256) (lf 891789698409218060) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224719085) (lf 828737102253850632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682637) (lf 138549404860492) (lf 8707908148962381332554) (lf 121506840682637)) (node (lf 516143) (lf 8855301946572114755638) (lf 516143) (lf 516143)) (node (lf 9150666052579048063176) (lf 115455096930340) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3383707) (lf 828739301277106188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 945847186716147748) (lf 1006706695)) (node (lf 3825508361) (lf 9150666003643397701648) (lf 3825508361) (lf 3825508361)) (node (lf 1495254456089550860) (lf 8043744296414825070664) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 7852679219) (lf 1062972120894373958) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 3277173) (lf 828753594928267302) (lf 1140973575)) (node (lf 33538930286643) (lf 9298140883638609985564) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 14965997631) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950812216) (lf 7453151213295266594824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159251) (lf 1116988373153112110) (lf 101160975827000) (lf 12282159251)) (node (lf 8120705081) (lf 8855256909476329340980) (lf 8120705081) (lf 8120705081)) (node (lf 1892515) (lf 1062972117002059788) (lf 1892515) (lf 1892515)) (node (lf 974943) (lf 7453376393276635529224) (lf 974943) (lf 974943))) (node (node (lf 778263) (lf 1135039058432458864) (lf 778263) (lf 778263)) (node (lf 680003) (lf 8855301948771138011194) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 1004396186532397094) (lf 16040943819) (lf 16040943819)) (node (lf 3375385) (lf 990868890010189836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3293523) (lf 945853783786012708) (lf 1122313)) (node (lf 15771984011) (lf 810733699934355484) (lf 15771984011) (lf 15771984011)) (node (lf 131955221397648) (lf 1117005965339246668) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724936103172250681444) (lf 122609640079442) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784716) (lf 3506557) (lf 9003056034351061729318) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 9150395804158429397038) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029609626) (lf 860288693024784392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410180968632) (lf 1044909887320260616) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10330573028833030750216) (lf 927841589735833654) (lf 1098979471933505592) (lf 10330573028833030750216)) (node (lf 67624059232299) (lf 9298023803242437673012) (lf 67624059232299) (lf 67624059232299)) (node (lf 1941733) (lf 891794096455729172) (lf 1941733) (lf 1941733)) (node (lf 1958111) (lf 1044909887320686600) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 9150368766067990708240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 1135009369001033786) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091627) (lf 990896932522786854) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178789) (lf 6789149498030877360148) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 8560117993903508357140) (lf 155659)) (node (lf 417827) (lf 7379562399781945344016) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 8855365002464456196160) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 891817741928415288) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3473761) (lf 134148203708452) (lf 10403029131)) (node (lf 131403384971431) (lf 7600923335263932383260) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810581) (lf 981897974907617358) (lf 1810581) (lf 1810581)) (node (lf 9298276040563618513076) (lf 1062970465587028060) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161191059) (lf 981874338628845584) (lf 909824986230259762) (lf 14161191059)) (node (lf 101717107957927) (lf 927837185985052718) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 1098983321566609416) (lf 16980353181) (lf 16980353181)) (node (lf 70926889361469) (lf 8117333079141820743688) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537050976269) (lf 105564055797824) (lf 1062977062656868412) (lf 33537050976269)) (node (lf 35738221977629) (lf 9150566944242804670516) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584161895) (lf 122606955348004) (lf 7584161895) (lf 7584161895)) (node (lf 3162371) (lf 945832893064970252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 990873288056700948) (lf 1409359877)) (node (lf 127005875298439) (lf 1116971880478769168) (lf 127005875298439) (lf 127005875298439)) (node (lf 128657491869899) (lf 9298239982621621616704) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175177961) (lf 127550328922172) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797105876965343236) (lf 3260781) (lf 1062977062656868388) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 981870486714155036) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 1080983764853325914) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 630578720528236552) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147990677) (lf 1116982328255512604) (lf 945853784188928050) (lf 12147990677)) (node (lf 4362543159) (lf 9298140893534214635566) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450662432) (lf 945860934504169484) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606975724) (lf 8117396129536604045320) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084564) (lf 981902377450422358) (lf 8707908153360427843666) (lf 990879889489084564)) (node (lf 1564847) (lf 100062001201206) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465800) (lf 14965997604) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3293453) (lf 8560117989505461846028) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 1062940778772611108) (lf 4765048839)) (node (lf 1333096278577676296) (lf 6862972507520915324956) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 12322920488879339945998) (lf 981894676372734024) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332403) (lf 111063492919370) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 3375481) (lf 8707691956389057855526) (lf 5301985295)) (node (lf 33538661834789) (lf 9150666010240467468316) (lf 33538661834789) (lf 33538661834789)) (node (lf 104575551798932480008470554) (lf 1004379691844468744) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554793) (lf 8707529810309797806088) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 864790088797028387) (lf 1098979471933276216) (lf 14429905047)) (node (lf 136902151184567) (lf 837768491838160948) (lf 136902151184567) (lf 136902151184567)) (node (lf 1089999768121016482) (lf 81370236092436) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2105595) (lf 8707754990291166740488) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 702640711807500304) (lf 1319063) (lf 1319063)) (node (lf 15302459524) (lf 9298059835337991585850) (lf 15302459524) (lf 15302459524)) (node (lf 15772246187) (lf 860288695038050342) (lf 15772246187) (lf 15772246187)) (node (lf 3490073) (lf 8707908114877520871436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899086345) (lf 3178841) (lf 1098976173398310948) (lf 4899086345)) (node (lf 1941645) (lf 9150395794262824747036) (lf 1941645) (lf 1941645)) (node (lf 50033618214931) (lf 1080981565829988428) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 1044950569250971730) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187983) (lf 3408255) (lf 7453313361573549899818) (lf 1187983)) (node (lf 93091568025198314593337364) (lf 9150404811357684154414) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057755) (lf 891787499385962504) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 6567788562548890320904) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1116992774085738550) (lf 8707908139066776682552) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 8855337974269622157364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986815079) (lf 945860935041040404) (lf 7986815079) (lf 7986815079)) (node (lf 8658067577) (lf 8707854069482969071624) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 7084360451406527102992) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865450695) (lf 900825483691229248) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16980517101) (lf 1062972118746890278) (lf 16980517101) (lf 16980517101)) (node (lf 3309861) (lf 9002758786880050085908) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 909808493555843092) (lf 1138821)) (node (lf 3557072901) (lf 8043645186436697161744) (lf 3557072901) (lf 3557072901)) (node (lf 15638012041) (lf 963875879816708160) (lf 15638012041) (lf 15638012041)) (node (lf 62129856946281) (lf 105015709204536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3162467) (lf 111056580591652) (lf 13624270987)) (node (lf 1974447) (lf 8855301932278463594524) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 1135020364117311566) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1099005865245966440) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1134996725959720976) (lf 1062947375842558002) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1080959575597350958) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 666609717040283660) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 7305712368694143107080) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127537679366701088780) (lf 109962102145096) (lf 1044943972181147718) (lf 85837127537679366701088780)) (node (lf 11658630518499585720348) (lf 1135006070466150452) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7584161865) (lf 12818284580) (lf 7584161865) (lf 7584161865)) (node (lf 3252619) (lf 1062926485121433612) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 8707854076080038838292) (lf 2483200005)) (node (lf 1035927981061849222) (lf 8855401004873196158992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398212746) (lf 981894675969966152) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1974509) (lf 945864779774967878) (lf 1974509) (lf 1974509))) (node (node (lf 86321394720907) (lf 3375473) (lf 765703200144965670) (lf 86321394720907)) (node (lf 133603213615283) (lf 1134992876326453276) (lf 133603213615283) (lf 133603213615283)) (node (lf 5973401673) (lf 9298239996915272777818) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 9002641686692668473352) (lf 2039929) (lf 2039929))) (node (node (lf 188435) (lf 864786796906020910) (lf 990889780731117618) (lf 188435)) (node (lf 8120639543) (lf 9150666020136072118318) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 76972190007308) (lf 942187) (lf 942187)) (node (lf 1153060609204256988) (lf 891787497708158984) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270363) (lf 1135024764781297750) (lf 1062977062656868440) (lf 270363)) (node (lf 96718788228421268288241696) (lf 1080963973644025910) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 127556167467044) (lf 7315742763) (lf 7315742763)) (node (lf 3440913) (lf 1044912086343712780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 93462515236900) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 783712103512260636) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13893197967) (lf 1117002666804510792) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 1004423676739420234) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 3506553) (lf 990883183661121574) (lf 13892706443)) (node (lf 64324987412517) (lf 7084360467899201519662) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139083) (lf 1004384089891045384) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 801715503818375176) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825377289) (lf 98962489376803) (lf 8560199078488010473528) (lf 3825377289)) (node (lf 136351858475188) (lf 7379562419573154644020) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047258149) (lf 1004393986301149204) (lf 7047258149) (lf 7047258149)) (node (lf 2105535) (lf 8117477194329896861704) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 9297861653864642740240) (lf 1269911) (lf 1269911)) (node (lf 56630687883271) (lf 1080966172667117626) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129722712141) (lf 909832139229970470) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473693) (lf 828743699055018004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900799099506311300) (lf 3359067) (lf 101160975794212) (lf 900799099506311300)) (node (lf 61026049810471) (lf 819740899189112860) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 1080983764853276748) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 120959097602136) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187981) (lf 3539327) (lf 1098971775351881770) (lf 1187981)) (node (lf 134702591025301) (lf 837765194645454894) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 945860934235734024) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 7748380183268449107976) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 963872585778118714) (lf 1044943972181000252) (lf 12550643867)) (node (lf 138001260044443) (lf 98962489573428) (lf 138001260044443) (lf 138001260044443)) (node (lf 108203214782563847118569510) (lf 81370236518420) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658034801) (lf 9003074032256896827400) (lf 8658034801) (lf 8658034801))) (node (node (lf 794657) (lf 8043591143241168617488) (lf 794657) (lf 794657)) (node (lf 1035945575865442438) (lf 8855337980866691924032) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584211051) (lf 828755796300333098) (lf 7584211051) (lf 7584211051)) (node (lf 3244331) (lf 801722101559345172) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1044916484390223892) (lf 1204359)) (node (lf 3691372583) (lf 9298023783451228373008) (lf 3691372583) (lf 3691372583)) (node (lf 50032947060747) (lf 981890278326222912) (lf 50032947060747) (lf 50032947060747)) (node (lf 1657386792662171752) (lf 1044940129259290680) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 115454627168292) (lf 7453250302387237781643)) (node (lf 1974417) (lf 7896107269240841109532) (lf 1974417) (lf 1974417)) (node (lf 65426781003847) (lf 9150566962934502342742) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986798647) (lf 630578717038575624) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329093) (lf 819744752848519196) (lf 8117459203021131530290) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 8855364992568851546158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 1004393985764278284) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 8117369107938839773192) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 119852807847971) (lf 8560235117180634153034) (lf 121506572230805)) (node (lf 1564735) (lf 7084387493895012302902) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 122608834625572) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 765688906493804556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 801731996492808228) (lf 10000375941)) (node (lf 7046750245) (lf 9298140877041540218896) (lf 7046750245) (lf 7046750245)) (node (lf 59929625468941) (lf 1135017065582264392) (lf 59929625468941) (lf 59929625468941)) (node (lf 1990771) (lf 990900776048754758) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 3506545) (lf 7453286337776762372134) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 9150548916650155622428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967257) (lf 1135043453861691488) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 6567707497755597504520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 95668451147822) (lf 8707854092572713254962) (lf 3691175955)) (node (lf 8120639541) (lf 7084369478396991160372) (lf 8120639541) (lf 8120639541)) (node (lf 1990885) (lf 1044912086343737356) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 990866690986704904) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 131952334995552) (lf 9003056064037875679324) (lf 221207)) (node (lf 17248559289) (lf 864793388137316410) (lf 17248559289) (lf 17248559289)) (node (lf 16040960235) (lf 134153237332004) (lf 16040960235) (lf 16040960235)) (node (lf 3178773) (lf 909804096448970764) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 828760191729549348) (lf 11208417415)) (node (lf 11745452171) (lf 6715425576528734748700) (lf 11745452171) (lf 11745452171)) (node (lf 16174932169) (lf 963883575726948428) (lf 16174932169) (lf 16174932169)) (node (lf 16309182643) (lf 1062972121162809418) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7748542329347709157414) (lf 7600842263877932630150)) (node (lf 64325524332597) (lf 7896017207143898185774) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407790235) (lf 860278797419986952) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 909801896485879816) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450144256008) (lf 1135006070465912884) (lf 8707809059874974351416) (lf 10330428900450144256008)) (node (lf 33539064487979) (lf 8043645206227906461748) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906709733) (lf 1004400583371014164) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 8117513223126915891208) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 783705505100316688) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 963872581281824826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824881924623630630988) (lf 945847187588923430) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440927) (lf 1044916484390027284) (lf 3440927) (lf 3440927)))) (node (node (node (lf 109960827576452) (lf 3244381) (lf 1098979471933243428) (lf 109960827576452)) (node (lf 11142328850567594852366) (lf 837755297698627612) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 136347495694412) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 127558314950744) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 783715955024183312) (lf 990885382684606506) (lf 1204243)) (node (lf 134152566751380) (lf 7896071250339426730030) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718491165) (lf 74773166751752) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 8707610875103090622472) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 105558217064483) (lf 115454627168316) (lf 12550627467)) (node (lf 1126004372998013082) (lf 927840485727911988) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638257831) (lf 1044940126843371540) (lf 15638257831) (lf 15638257831)) (node (lf 8657969217) (lf 666609716570521612) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813393) (lf 9297969740255699828752) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 963875879145537600) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 122606955724842) (lf 7449927727) (lf 7449927727)) (node (lf 3359023) (lf 801722103438393364) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p33925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc1bf528b82ee06c2307c60f0c16153a944c20d0106096a943c4c118914a1625c84b5096e315a941d28302ba05647bd52839f56055c7bf50f1a3e61eaa7f8cf051fe2056487852818eb21d3c3724c7798ee32142778c7ca4ff1dc438e527d841a022c12d47c3910e1f0a3e2c8270f8949ee2a185450e0547562c491d4a4f31e1c39952778bfa0e9c064827ea4eb1dd41db52738a2a1df42964737817a02e439b805b005149c62ac8031245103e62ac80f8a4df156c2db820d010648bc12c926da3e61f9a935d24f0f061daa934c5210a3e0fda933c6d30db61daa932c08b04b1201e46d8806a4c7153c33985f2a4c30454240430b874a0c2a91ac3a12469497e18791d4a4bb024c218525b82f205d4218523787421df491b923f24b320a492bc8ed0ffd065e28a852d032e4956445925391c61f4a919c699246549468fb8854a49f1bcc378854e846b084411a524d812610ca8eac21123a9492e1d483c0a493158433f85a8a48f158436c85a8a48b070407352438dea143439952418bfa188a91fc5fd043e0a0291ec093086948ee28a81fd246a14b491cc8311123224c4485237874a0cb491ac1fd077548ce1d2821f0bfa0a040e1830ca4571bbc0b8836ca4370eac37f92178c061daa8f5c51d07561c043b5516580860f3a8aec59f0db9454e33f8730836b197c08a82be836706cc0e681b48f3714e43cd85e4a20f0d0c1998ba2a01715d402783de808f011c2b19162808f011c7968865849641da373c6f70ed51b8e37387510dc5211622984328feb22b43f547c1830e04ca3c8c711087e1792023d1eb008e41da07cc7130bc9011e07c87910826011a3cdc8ab11b6225a3c8c56901f2459c8a980931f5600d411f90c90f361fd43c887e710891e6e07c9153013a43c42db8209010200742a0853b04b209cc11a40f9a42e15a48b3921b0a8241dc915803d0052441c07c900b006e159c8b282090aa214f429d87c1046a43c413985b704361f9c3f687910f361fd412c808b10ca454a883c6450c8e457408a9106a4631c44337486590ca10d207cd0772436150429d8e171c3608fc8648235051203e2917c209006a086a916c5b50bc548ae2a082ed05ae402c883803b021a00a2914c209244f0ba410d521b80ae485e90b90c8915b23344565217847e41da8f5c56722c945461748e198e2619ba07cc541007600a48fe80f900e91f062a0853b047e1f02432c865118e486c337871122c138563cd88c70cdd2116104855104360ba48a347c98d66053c18f47c1a1920a0c11a44678c2a119a3d3c45307e5011e2b3916520ee0204023900b0f4e3eac21e856722ca16d41e2856922ce1544247848922c2457438884c7240647ac21347a7a0ee158c8b187a70f2f092c79640478ace45942da83c50ad2459c2a880810412385470c803705da1f247d5809121e248843f387eb0fda1e443cb879b0f1e1fd442288ad0f82231c12d915108724584241921722ba05b432281030cde1c4c02351518b6a0f1421285e30892185407b84668f93159c8b285b5010245423d3c01d002e1e8e0798076808f048c00981eb0272066c3e887d30f4e1e8c3ee87c90396011c0b352258cba1c0416052238206048a910c55d05da086a90fc6b3029e12aa90ec1f1039614ac3ee88ed1111486e26284d522ba48661e38645020611da90bc209091a120c8b3915d05da040c10d921582461fb445a87c0a2a3156c01a8209078a10f490a916705da086c3f387eb0f221e5c42288970f5a22b42128427016602bc2f285e3089213dc070861522c2120c2338411080e45748b191510c8a15c429c5215878a121c246915d22c2131c0c8843b084e02cc909c84511b61eaa908c6cf0daa1daa907c041079d483609e86972417059c36592098f9e224c46b48cf874a04ec34c830d0d96204447688ce80ff1bd4272407d80fe005403e52078afe0c5402f8236a40b47f409952038b6a10e42f252018b9e027421951ff8dfe0dea8fec10b0212079a8fdc40708a60f3c29e8432a38b1484308845c8e6f06740d180b903ce04248e247358e6a1d3c39b51c584220304014819d034647128e8c21505ea474241ec887107947e63a6862311d647de47688b6a3eb236c42248378f2220da8f9c8db0fe9479e2db91e6800f001c00185b704b147c63cd88648013002400088a78ae20f723c9c793114d202e3cd880a90731e4c41c51ef908e233443151e7915617928f2c031005a00ac8f291e71f2947b62f291eb908a236c45551e98ac6479e20883ce909718ec2d5479f8f3e212a8f2c5631f29202640487f7919a1fda8f1c1f70a2a01b429691e181d6477e44787b9917a1ee28eec149029a00a28edc14b028e00a28ecc6f502f213928ebc0c901d14756031823687730e841dc47a58bfa1df428b80c903f614b4444888f0f4e1e9443b87b91176134c073843d0c41474e178810d057d47460868657057d473e0e781d70361473663f84b518e1472e0ba81790869471e0e881d9036144368b682e920f10b3688682cd238d3ee67d18f8905ae3ee2166c2cd211e0b2488c510da21a0b7c16382db20dd47263ab874f02ee0df2166c2cd05c641828e3d1c7221b443416982e920bd443683f82cf2219471e838910305ae453a8e2c05f03cd470e8e191c5005a00c47bc51c5a3863ae401a8e9ca38700bc01980371d3d) (ReplayFast.packedGroup 6 0x39a996c4fd252d4cae0b884d2a65318045c0532780ae08d2992d2e10a594916922819aa64704f40b353218eea0ee298fc17909cd4c7603880e8a63716241fa531982de13dc98bc6eb09a54c562ad92db0fea1792989d25704fd4c460c1870109cd18963b084ac8c3f189439e861ea61f07bc986c77f07714c2e38f87430c414c2607493078f7620c2982c51f08f24762981c7810771495692a819aa52f1e0494b53018196113a97fc7b901d14bf645d8622a5f7066c92a852ca5f31bd427352f79066230297ad2ef0a5d1f3e3e78830a5e717ec31152f18a5a4bbe44888bea5db21543d952eb81f601f2974c29f052a2e64573859724814b9e3008280a5cb03a490e86228faf1ee43eb52e38dd61342970c71f118e222a96fd2dd259f477c074528fa51e0eda94bc3b9251f20c4448852ca4eb1ff43f15265827a058a931c179171d48ee029805503cd48ce3ce87e0a463157c2d451e1a3c24b72914c1cb113d48860738621243b1ef44605217803a01d2906c29315cd475e1f184aca2bb032c074515391761882410c8211129454608a865f05811cde01f87369753159493148f78a2a48723d2c4ed0f49065e0f8819691eb0cd491948f389724832467c337119d23c62ac923091df15748a847918ab21e42476c3a1247523ae1d592ce91c71bcc90b48e1874e4a3a46ec3af252d236e1a48ba891ab0e8493a48cd8b7a4992453c3c3114d22f601b92209127157491448878d4a457243dc78322a50eee1d083ba84ff0e9c13f4257841a095a12dc20d04b509661068258906b07e48eb452d8a2a14b21ecc3c307b10f7e1e183de861b0e941864281874e0a0213dc3a704f510961e2842486130e941844307874a0c1a13ec3a704f9086e104821a855b083c15643b787420eda1dac3a107690ece1d083b288eb0f1c23a43db87860f6a1eec3c307b90f861e183e088e30f1c2384473878e11ca267c517099d134e28b84d2889f146c22747dd906a1f72419c8351065208641a8820902f20d440b4805906a20123dec8350f79072e44981ca8fb3224c3ec48519126214242dc89310b5209e449887a8f77224c3dd47cf91261f3a009c8270025209641388248fe3209c3f847b1904e1ec2406c82710191e76443879c9107221c44147af910e1eba433c88710cd014645e8050917722f445d4859917a2162421c8bd1085203e46a880e90db2354436484191aa2102463c8e311c121e64718878909f238c427481b91c6206a44dc8ed11351e8647687a090ef23b443b486b91da21aa42ac8ed10a920664768818902323b440848b5916a231a440c8b5110121d645a8874904722d4411487f919a21fa423c8cd108d1eb646687ac90e3237443847e591b61f923c7c8db0f1d217e46d885e8e9b23cc3a648a391ee1d32450c8ef0e99227e47a874c913b23c43a6489b91d61d322bbc8a30aed14e644e85389133226c29c4897913214e23f2c8970a711f8e45085388fc3227c29c41cb8fc6072a3efc7e103951f763f281ca8f531f7c0e547a18fba072a028c7a900a1004e3d080128f3b1e7400947998f32004a3cac79500251e3e3c780128fa707c428a852d1116238c3e9816d03322384376871d111223b440c82d906d9489e1048559244d0db61d1836c86df0e8c1b744d18a2e1342251c5190945129628c84a488a3146c2284423878a108a213c3c5084d10861e2842088ef0f1c23b452b8a2a14aa293c5150a4d14a628a8528a593147496452c383fa4b0a95bc3ab256d01fe28e807e87830ea41e0529b84224a6a94ac3ab2529497e2c4925ea5bb07ec93952358f0248d293ec5bd24f9498632f9260a5b7156c9175225842a4892915c3a32455402e1e1900aa3ff0eac8ff51d98a1a4762148c3af05211176290845c89c3147427051d3842a474a18ec3ad06390c861d6832086470eb4191438187560e021bdc3ab06f50de61d58378846f084411b4233842208ca11cc21104710aee10a82ba857f085415f4231842208c2257c51f095d12b628f84ac8957147c255431b875a0c6a18fc3ad063d0b0e10a82c2857b085415e42c1842a0b02134c21304d1129e28f84a68953147c25444e98a3a13a2272c51d09c9138e28e84e289cf1474273521f8a3e487a0dac21503691f261d687c8a5b301048f452078422481a96bc03b253e04ca96ac05b04694b4e44687cb91aa1f2a5c3c4b5170d4b462a2868e9027235440952cf84ba0de2966c17703551fce92b87f2a5971f0c46452c9830201fa963c0630b120fda962c2150dee1bc416140d581b2035401452c38a2a1e0429552c18dea143439852bf83de0e1495ec16d03314aee2af85aca57307c444a81990fb720d43ed52b78dee0dea297c5150a5d4ad630286030a9d4ace44688d391aa234a958c0bd03654abe7a08eb3031e3b32955d2ab255e064c0ca8e9ca55f3b2c0c78eb0a55b15fc2d452ab9d863a9c0c88f3ea553015c01d8074a54f1d443ac872ca54b1e142f7872ea547147c35783e909594a860368a4286fb0eac1be47fd904e1ff25d4c34306662ea294fc01f00e94a760bf837ea537015c11b52998b0e160c3b5529784ba0dea155c20f05554a5637b837ca527301c55a838517b1485e3c2921687831e1c1e05291842215fc11951f781920e942fe877d247e188c3ffd1f70ffd4a3e064828086ff0eac1bf528d8756)) (q (ReplayFast.packedGroup 6 0x63c530ca6314c20e1c53854258d7a065aa11c3ff0ae2508602583dea83f1d5c3b286e4a81715f41fa54078ca25016083847485930eb41d4940b05923724a028b3f0686501a59ec8b50fd90b266c583ad07520b24a058b3d1ba550762468de6967b0eb41d48b3f07562cf43af875703a6076c1af8387070a37145a48a5f04da09ac399848f03555026a048354a83700f48f4540b875a0ea41a9940aa833191c33654178aba191ca0ac66d2827232ca08c7f10435503e1d783a901f6503631d82a0a8170ccc6e754098eae1d9436e42c98592501e1a98dcea80b0eac1d682bd273a195c6a98df105da362aa01c3ad075e015c11854018bfa18829f1c4b927c54ffe3bf933583f24cd232cc65d0cb14ff6376871ea7f715a49075371819e4dc29fcd1f10a714fde0fb81630f96223429753f583061c0427253f38f0619fc37053f183ee01bc5c753efa60e0eea9f6c16d0dda0db29f5c6b106454fa63b984ef0a594f9e3c093e583f614ba0a2c6a1028a0c329f1c13d0d2e128a3edc4ff0fb54f863f887e2a7bf0a8c33182fe8fb70e343ed53dd911a223c46988bb0d961d1430d4cad897e12d465653db8bf618829ecc699066e1b1292ac1f102de13c492a852aa79f0cdc9e753d7866e04ec34c830ca50f4a1c8b786c123814a1e35e86c322e54a16942928719494f4e25e93d29eff064c0ca8f7ea5e71654979534d83ee4d329eac1f702cd4f4e25a84bf18954f4634b86c6a79f04ec9e253cd82e606aa9e5c4bf2399100e2cb8402958f13e427d84ed158d4f2623c84a6a78f04bc0d552d3a5a6057a9e2c77903ee12fc9a653c383ea0e443ba833b076d4d563ba86eb09e64d529e0c3ab02ee079a9dfc17706fd4e3e0a2938ea6bb0b149ce82cca60707f4981532b8dde4caa8a9c4ff0bba1dc40f8935d22a64c929dec1ed0ee202ac43545af8b5e14ec2d8524583da1eec3ec9244a777477c07353b982ee04e29dbc1450d42072c40a830aa76b1f7c073415383f6145407487b30f721e8444781530a5d4ece23c84aaa7631ea43e5815ea74b4e940be82baa75f159434753ad80de059a9d2c1b5274a0af29d5c12103d606629d4c1f126b9207e40f8198a74f4e9c56584ff18fd4e9e27e84f915694e9632e84e4a44b1d64912831ea74700ec03b485990b2223a9d0c21d05460c8a9cfc2a524554e660a29398a73b043415d539b829e12b29ccc51907461a84152830b102f205c45153978196032459053258ee64c929cac4b5193d4e4e0bb81aea723070c074538f8d420c2a9c6c01f02654e2e9c58166a5db4bb4074481f8fb2207a3edc16d0dda1f6c0cd538b8f961ea28a9c88f0e86454a3e9c4fd0fa54e2623c921ea70f1e743fd53858ebe1cca9c1c6ff04ca0dfa9b7c3ab26dd4e0601d9377a47601d29afc7cb105a0eea994d25704f94ba62498734a4c714b48ef9360973321e44454b95a60e48d25bdc1f316e301b40744b658772066c537c7d9106121ae2ee92208f3321ac444852e832f065c14f8a6e827309749464137827204dc155880b0f310dbe0b6836e94df2e540cb8a6f03fa0a6c5b24ae78bfa48fc3ff862094df2dec5cc8b950efa065c9948b6516e229bc0ff80f724c614b44768889111e495c45d8ae7032d2e060b9817500512dc69948b650efa065c27d852d11da2224447925711762b9e14a8ae70bfa4ba4920824316e20a0423080cf17014ca614d8196a4c713ac276926286df0e341b752c182f206c23efc7b90fbd4946928844e90af21e442b4b878b2e01c497249fd82ee4a320cbcb8713fa2e540fd8197053a0a5c5b28ae70f0203245bd93770a5a23b4444888f24ae1ee4074807104822dc4470845f26512e760b98127035d2e3e29792d302d12e1e5ca8b990efa27f40fd819726be2e74960829316ca2dec234852106860eec476883109da22445c7852f23b211e45c352c1a5820a823d2c1710dde1e929bfc7510eb21cca9bec7b111654b06573935f173a2e545cc877d13fa07ec0cb82010f0e4d6c96e84eb16f611a42768521171e05e48ec92c1091606ba9bdc26904e14d7e5ca8b990efa27f45bd84f90bba4b7444788bb0c4217f4573829326be2d929bcc775070e4cd29bbc4f909da2e745c787850bde490a9bac6ab0ed54dce20d93718c02113a9b7c6fb06fa196632c876a84ff180413f536d84024a2a9b5c83126d32244297536780b201da9b2c5cd04d14d8e37f837ea4c7498c0d8532186860eea910c0c90bfa4882906c3932641065e4fe8a6f16f602ac0f68b9509f6065c5cc829d16ca1e04296888f052e4d8a0cbc4fb015607b43be92dd23c2223c3dc80e70382065c9068b6502ae23b2906c1ed015613ec96e888f0f72039c064920ca6c72b9c3dc93618192039a9afc34311d94d7627e87730a594d6e44788bb0f72222492b80c90bfa4904470824501d14cb61c9932ca6b3094493b436f8dda0dba9abc77526ab0ee438f9353918e20aa94bc1fd252d4d4697a8620a69f07ec03784bd269b14bc9698166a6971df497092dca6631dfc99853498f961eda9a3d1df0a5d4d1692b87b2a6871bbc20d84d2a683476c190533f819e1142996c1ef26594cf638084e88bdb17b42a7533b88f213a2980c5fb26014ce60649334a66f00fc060533587724c1c07353338bfa4cc6987932fa5ee18823edc71f0fb623a23ebc19b0fae) (q (ReplayFast.packedGroup 6 0x1c5c1824da58a9209a26c8c10102063644a218da4a87b20f43f054398b7a49d493e40a7814e1e3aa1bc8130f5150d62a185f2a86750043ff88e0a83b1a1436f54058a921a3aa01c78f27971eac05645d98bb21f929b4c3ab075a0ebc118801f058615141194e13810602ba707c449114d34762e7809d04d10b261648d1d075e0eb429d82329c0316dc3f24dd79bae4f2c6364df18b7a10926ebc497097247326c5c543086535869b488149a3b0b2468e83ab0eae0eb43b283af0752362c1e783f92806104411882331b8a011400f85450ad61b9416188db1c02383c6738e171ac2384c6eb86511be1358624481591ac137c61ef883b23e205646b08489280a384a6f6c4bf193937ae23a8de7a3e220ea6f1c715286d377625a8cb09baf383c24c8e129ba71e0427688ec9b9f12e425f8a34947328e425a8a429b8b1d5c1d68765075237126e4c51b019e072a6e2c35906a61a1436e4d8b875a0ebc00a823088cf112407084669aa7219c3f74d1d875a0ebc66fc58900c608e2662c5a50db92e7e2e1923c860b156c10d87f524050b261828d53059237ac334c563066b10448b242c99b16155c33487ed116a0c146a982c9058a124c6f88de3066a0d8a334cd8b0cd234741828d5300860b2416292db1bda159c8f491651bd6104ca23466981ee0c146a984931be20cd46c592d91bd6155c6f182c9058a1af433688cb0fe2010c334803119be104c0978a7580ee249600e80c08cd3362c2ab8668919f18ec231470d8fde1ebc05944858ae20f621cbc08b0b7a109a182cb9f0e1a1fb445a82c9058a362c01b87ef0f86048c4678305072e37c2182c30505920b1419a866f0726374a1cbcd8b006e2e7c16482c5072e379c38687ef0f86048c3f38807060a378c0ad8dcf05e6374c6e48385055a19442428ddc919f362c1cb8de70aba12346f8470d9b1600dc10482c9058a086c45e85510aae37c46f5943d0e190e5e6c58209119e37c445e8d8b173e00dc16482c5072d233e5cf8d8b006e0b24162856f0e1a0e5e1cb87ee8e1b337c6c58037075a0ea438685571bd6091c6e786d906b11c366c5866985920b1410d43978f860e5a2b7c5690adb00f420983ce860b0c146e94397a872048a1b1c6bd0cd90c1633481190756074c0ed83a9119e37241cb8d1d0356063c53d835f1b8a09b44678dc9075219a408c81d303b60e5c0d583ab1a3a063c53d835f06c60eb453a82a91b160c146f5855705920b1401b821b0fda208c1ce8925075e29443f38209198a0e7c6f68dd70e1a1f942b6856f28650e5e4678dc9072e0d7ca1a43978cd20b244678dc9283a37c46c583051bd6155c162803704361fb441187e7100e2e7c15683970ca2064c6ee84851bcd50d61358dc4919f50746f88d8b060a37ac16482f3119d50766c583051bd6155c16482c50cd200dc10d87ed116a1fbc3e181190cc60cd417f94431bba488c0c788ef1a3a09bc6f64669860a0b246a9941d05ee37aca228df1066a0bc46e48dd31b16155c16286691b8a0d7ca1a826f1a3a00d4a0a4669866a362c16482c504d609b468e8ded25b61c4c3f688b50cd1511e1258cdea88b0b2417b8df10d7a378aa0ecd8b060a37ac467c2491b9d0c161828b9f1b1600dc08c82c9058a233c299855d1be2507409187bf10be1234a23868b2889511e0e981db035d51166f383a91536121c6ee8a9509de11daa0ecd8b119e15746f8941d060950e60c98dd2919f233c6f88d8b05920b14182803704361fbc3e18b9f024650766e9819328390cd632383351b912e7e08181011bba510c6e448cf9b160b241628305006e086c3f688b52872233c6e4864705920b141d683a90cda1adc1ac48cf9b160b241628305006e086c3f688b50fde1f0c3f3885f0b1a0eac1d683a9066a510c6e98ddd2446040c337866d08ea1c2c1c684b9119e2e7aa21c3ab075a510608a865f058550fe2e185f2a87b1044a1dc03d079d50e61648663060a105608c8300866b0eac1d6863f0c8a0b0c08a8ddc860b354c6c582c9058a0eac1d683051b920bc417a810d1b9e37c4161855d0c7e0cd420a821b0fda22d4a1c866c882b362c0158031082a337aa1cc6c11bc50cd61828dc905920bd41788334a86f38543f64dd78b6e375c6e254359bda374c3af83ab0eae0ea46f8872f0e262f2a579c8ad0bc11c26a1480ae860b503c18244158abe10541e743059b16337c0188dd305920b14182826b04de37146f6835f0ab6086c3f68823286e0e62182ccdf1ba6362c16482c5198a0eac1cf83ad075e0ea468e943d173e2bcca1f8ded04e24b6c6eb943b04a21fb43f59439104622b41cc80f90e121c346f8943505ee0c146e7543f875e0eac1d48af30b1a174c3188bc70bfa50fc50288e10ffe187aa1fc3af07560ea457983ad173e337c1cf861f116e495c91f80cf178211840398bbca87b362c0188dd306be3714a0680e1287a09b46f6543d9b160b24162855b25b6375c3f787eb0f5e22b4a1d80b5071a1792a1dc43f091e379aa1ccd8b05920b1496d87eb115a156c2f094378e26124c6f8540d875e0ea4a0654358bfa50ce13e9431900a228a5d5c69927ae1ddc40b43359ba6373c6f8875f0eae0eb43b283a91bda1cbc3898bab066a1b84618542f870a2d52a16c0830165375e1d583af0b6616d4134809d1bad50ae2db9288a8531eb43f554278356) (ReplayFast.packedGroup 6 0x22d423b8475244619bc3368517027a062c0c481910ede1bac0a186970e3e2394473886d104e129426980850f3a013467e81ca8287219c25c8474820b08a4a37855d0c8a0f2c01e804300560054082949104361f9c3f6885f116a11d433684971d92126435e8ec528163b32082d46f0aba191401e80430056041476082e304361fb445a881b0cd9041600b8043007a0144114946f07960f34015801b0032005466b8cd30286153c32e9473020a3aea0a1ccd119aa15741048645078e15ac3a684351d8e02142d882c504363b0c3f387ef0fda217c3c787e50f5e22d423b84750b7216ec337866d083a13340a1870b0d2e1c34057889f031a031c0e545b18ad6151466b8cd304120b0415f835d06260c3ca1c8ebb1d7a08fc1b98ecd0af2499c3b586390b611d362ae8645098a11dc43487f1101908a6021803d00a2040ca37874d008600f4081855d0c8a0f34015821b0aba1fb445a866f045219b240dc6c11d9108a638282291d9e17cc76486bd0c623b32114c8ef1d850146a37864507960f3401e80430056150c02881031d72157411487ed116a3b243a6866d0d6e1af42d68ecc845315744064105847e3b342d685ab0c56499a028d46f00a219141e5803d008600ac00a81051d723b1c104855d010a08a43f3880d84361d361748ec28453150c2d983c710be1f943c78475092e0f5ca454105a8de00f408282290e9a514c3a6855d05da00f4082822900a216cc32283cb00560f1c43488cb0fc611d433686b7101a15c41eb88bd0a861f9c3c780851eb64aec7ac480d879600542a1849707ea00f425c8f488fef0a0c11a474d807a150c322802b08ce21a43e2869da90e3b6a2e2c0850876512a233c3cb007a005423a88991dc508a6104820d1dd2171476a4105807a00ac2ac9475020a082476d41058ab216cc32283c7020a1f94015855928ea01442a18645079600f400a83c723ea217c23a849707ea08a43c783d71dba3d1c11cc559117a1fbc3f587af08cd08a60428f38820b00ac2ac9475007a1f9c45e8eda80a300f4021802b0b86014475c8ee90ab251d476d405184520a8c00a80190056010c01e83cd079650ac2e785c30b6619141e382090aba014410d8103020a1f9c3f68cd519a23b3c75e91f30fca22d4477926f251219bc33685ff0dda1dbc34a88a110360db2114c03d008608e4028810702063afa028c55d002a00640158043007a0f341e5942b0c8a170c2e7821b0fda22d4336866f0ede08242d983c70fce1f9442f854308ee11d428b84970dd60fd43fb80511e12126478640518d3a0824041926f0f1e0e9c2ff8143019a08a41eb80510e991fde7898f4f01060f5c3c74239802a00640158043007a0f341e5942b0b9e170c2a185b30c8a0f1c75c8ee91daa3b5c0818559041a020c3fb825904e63b8c44c847510d247c440680130a720aac114830304723b4a44cc4970932524a3fbc5430b660f1c3fd87f710ce1e7444c8475092e0f5ca49542ba8565246a4882d705b23ae2a48cebf05da3b5aa15c2c50b9e170c2a485430c8a0f1c16082bf06ba0eaca488eb91dd23b5408182e5041a020ca158ed90ff60c3c433879d1da611d4027849729270fd476e54918b9e172c2e385c30a8616cc10482ed0aba0b8c66b8ecf1d7a3b04a15830f0fee3aec44c857329223b32a37c03d008600ac7688eeb020651bc7bb855b292551be01e946f1eba3bac0218ed1020600ac00b85c3086a1314a4a885f08ee14cca495495807a3bac0218ed1020600aca4b9494a8df00f40218ed102063bac1e5802b002a5264a4e8f6b1eea51bca4ac7bf0246063c7a25491a4ce16b2a37c0850412040c1e3885f0f1e5244a4a853328dd527e29b8476a93b040c2ab9492a93718bc2f985430b8216fc93392baa93300f40218ed1292e3baaa37c475092e1264a37549785ce3d12233c8ad08cd52560819493a9063d12a48c57f0afa3c040278f50a91f485496d548da44611dc42f87bea9170fd476254899bce11c2386c55d05d21c3410d548785d6063c91154858dea1382a41c2e7031e485410d54818b8610caa3fc66728fb17742cd547b8b9e10d2233c5b5087a1094a3c84670bc551e6042843d015d109604285b5084951de2b883ff00960f72a3ac2eb1c32063c46487c3244551ce1878236a8e31bdc397546f87ea3d42a35d46b07b151b6453946b9bce11ca212c43d084951a618782be8d131a2439754678a7a14ec22983f3003a10ca8f6c0850b6a10f48f68424a8cb098c0bf8378a8bf517c10d480b806e0d7c080825b0ff247cc40587e7055a14cc10d546389822b2aa30c7810a59517e40387e696cb07bc5b24227820e194423b42258592082c1d583af044e08943f1878f0b660204134545d801e0ab246cc83311b122be45a88aea8b71dec36388d928b320cc1dd4ba194ee2e8c1c28ba0a8af131c23b5379819207e49bc54558f1e1efaa29c7f1117929d601c8a74a8a3006401180c091af146423a439f87560eb432b82f30579021e3228103078e0b24105839f0fce1fbc3f6885f0f8622d423a8477244619b433784b90d2e04f437584f702de07ac3b786cb11e6235c024882703961e3c04384d29c33191470c544f8032008ca26c0f701811e8e01c87a28f2316dc3c8544b898e109a3fac7f50bc551261d783a9054148de0679236a88f0eb41d48358a88b)))) (q (q (ReplayFast.packedGroup 6 0x92c6704d8f8a3e148472644cd897e133264fc499193d35e624986b89adb03c49544d69861e0af26afc5210c6e35ca6adc567241d1ae62658d190d7209bc6c346b989963464700856f0d7235441048d5b1ad236246af856f1c46155c1e288970f26132c68c80f70ade35442ab8e230a4235e423486bd0c2a166a6b4c5691ad110de28e8521012610da6adc5b50b6e35b46698d5a8d731ae46bc4d699b1e132c68c8041091a35f42ef8d6d0872131c28f851d079e31ac6bc8499080e35a2700c5df1ad935ce07b84689abf147c28e86450c8e35cc9308d5e9bdf07ec8f04dc7841a154c70047c189da32e2265c4cb047216e43e08d509b1f121c6b947c18f8216e42658cd30ade363c2478db5091236a46d78dc70926370a6e3c5530d7a19143c888af188517562ea859a98871c4433347c18b7236f23d7c6450cd916e6265856f1cfe16e43d78d8718861f0467e8e729887147c29085730ae2310a3e0cdc70aae082428e85210f8216cc2174dc7810600d428e85210f561f9c72d824b047e0b146868def00764aa407080ad030e10c46abc02302651f061e391f30fca4a24328864506ba382c6c18e9a8f5f132c2b787af0f81338e18782308f8314742908431085e00742a187c1052e08d411f8d568f83148423480fb052a08d466b823d1aad1ebe2dc84cb006a15bc2ab851d0a4210c42178017004614f467187af25b6092c16287c10926123c2b68d050f22344a3d7c5b70a421fbc3f587af115a384c74a85e299c710fc247856d049634123e0c8b10f5e1f04a1645b98996334c6ad8cd30ade092c11f8ce30b72371a73fc239099539d608681329887391c9638dee8997132c2478c429cc303ec2324e4d8ae615c46c6cd8d258e367a720c1fd0f020eec71ad2392585310e2658d6d188615bc3aa8763091a36246bc86dd0d7a120c64584991ae5310e2b78d690a42147c9638d5707e2091466b44cb814207540ee8e7f099635f46b681ad1885388e28f85210ae615c46ab92c71ad1310e21d8d890ade1d543b18d790dba1af46218c71956a13c463f46b988020fec66b83f11ad1149655384f118ad132e73f8e410996149421d84890eaa1d8c36e86b918a3147c8e64c438a3a31e235cc43b0a3a399c2638c788a4b390473f84cb087612242b7851f0a3a149462186bd0d72399c2638c5103ee31ac29781f7064a22343e5926498a3147463a4c438a3a3a2473a84c718ea147c28e84b318d5149629286bf0d7a386a292ce890d86388a265c56f1cc2149426586bd1ca514963aa87630db9132e2b78e5309123934265852508020fec67a83f11c69149628f8c57096a312a265c51f0a3a101c71a8499193e32942768c708993147c29085730ae2376c9638e3488df11bc1ea878e893b032c0fd849ba68e03a2225c51f0a2614742908c4318ae3144625844d0896149429184cb0992127424d92289c7b147c2908de5258e38f2724c51f0a4237d49638e489caf04341604e419cfe390472b4e9581c218542344e418ade3a443aa8763091239ac36e8e7b0d7a147c2908c8b0932390496383f11bd209146824c8b8a3e14742908c9f1916106c6384e8d8a3e14842b985711bd24b1c7204e7f892635b42438d7d014207540ee81ad087614746b984c71aca06545574e5b8aae48ba6eec4c7044d360e32b810d05ea0b022efc51d0a42497224fc1f70bbe127a44ec8d31139350e01c8d0981e601d22b7cd431cfe124c6c181590ade34222efc77d0ee6177a40dc6451036488a6a1cf090a3a14847a78d4324ba396c6ee8e9508723a347898d0901e6104c2324ddd8a423c2428e8f4f1a86497472d85670ada37746844f4fa576396c21e843b1d2a3a342b3856d1e9d4aee28e8521047210bc74a853d087e15b47468f4f9e2634227a4c4bf191539c607b84649bbb37747388e8d1e27123c7894e71898e39c42448f139b06056473f4f0da5661b2a784cf0d0a3e3c2473f4f0d8eaa147c3b18e7f0dba4732784c4b9097e31b26eec7550a3e1d8c28e8e7f0dba37b46ee8c9e9bdb147c28e84b91bd93b261a488f291ef1de447b4ec580b249a275ec5b50872131c21043f18a3e14841f84dcf96ee299c2788b7487e3016420583f099fb147c28e8521086210bc01185490901334e28e8521013a173c21b4cd18cae0b0224fc4a1093e113422592289707147c28e9260947319fc1ad489f8eba1d5444cc68b0e61206e965866e901b04bc0d7427f819e09fa3d6c51f0a3a31ac2778c728f3b07c43cac71f0a591d36081864524651b9e37383ba8e3f4bbc311470d815e1eb43ca470b8efe0ed2373d2fd105d1a769a9871c8c73005429d83ce8b73015c01d80fb00e9043e08784808b630c3c1a944cd89722e0a233c29b06b5107618182aa86c734a49638d1e8473147429082298b8610ba0c6c70103060dfa0c5c063263506263c486e480a31e14373404d809a00f40218eb928de01441758eda820b373c51c405180a2232401e80431d72040c322802b1dc63b6ca4387bf10be11d423384991dba15f4773855506c5014601e80431d7200ac3e1869c809b0144a378229020a0134176855d0c8a0f2c01e802b002e4b6c3f387ef0fda217c45a84770cda13140a1843505da4b6c3f391f5041208e47aa404d805608a4a37855d020a520c17682090c8a00f41e388bd0fce1fbc3f6885f0f86) (ReplayFast.packedGroup 6 0x592789c1bf03311f4e3b987d29e1b32ec25a8ca89e13017c11b4ec5a12a3f6c16c90629d7b45441914e238ef2388a74dc0630469392602f8e489d2b52447754e8d802e007403d4e898ef207dc25f852e9cff3f4c16c903e9c9b12f49a64e49862a08da71ec83707bd38e608682be9c4b1afc8dd4e2389763866786852e816b1a6436540b1816a000c0584e0b85e206aa703d2b30a5d227644e86ca9173234c45c461b911e22ec30d428f851e184a701d455024537fe0ff81aa81130404044473784221cda6fcc035291d202e168880a971f07dc5c74c438ab2310a6fac2eb1c3137b62ac94749bcb12f49f84de18bfa50ca6eec77f2665376e0fc93388fa70e2c3e9464d83f61932017c4b3005d01461d580509b930e9c6e44dd5819e4dca6e8c171268537360fc93609b3f0e9c91f4d8f871a4fb26c6c1ef2419233610688cc917b082445e4d798a3a47626a1c0831a3f16dc12c4ce189aa10d2669c6b32735331e2bc857b0ed51fde2bf87f699871a641854cb984ba0632228c52d10b21142650c17909c9322e17082e51dd5312e0eb81cf0359017602e81e6975b2eb47ff82cf1fb92eb617382d120d12aee1a6823295432a8416b82d5204d2a867fc82ed2245267e4cf914305da400a4cfc2d705aa40ea476c2f1035d22c6164823f0476387a433c6590581206e29080d303cd1076259841c8fc326d425a89c08f3f0e0c1c28a6a85df0a9417747998c12153a326c0c927764b722efc78111d916ee06585fb08a1127e3c186dc88df13b496e444d8402492a21bc6850dc5109e0f88198883b1de49e84363806e0bb440d40898c8e0aaa017c77903ee1e649f1401386c60f0c0ea81dd0a3a14842c68487002600bc69c8e67099600cc08c848d035a39ec0c881550112394c6698431047237fc0408e85041a10fc0598aaf155611bc3d54089898e10ec557402f8b1a02242b4848d092600ba044c3630026147c0ea81dd0a3a13ac0448499092606b40aa83d518da13d464e43d58a3e147455041558a3e14745568abb09da2af2044c013090e15a42c68d3302aa132a009c58d0ad2121c00983630926022435c81558ada056467d40898ad21234249802f0d72177c24c856d0112056467a40898a3e14742638c9d18d613e46f68ca10cfe322a017c6b90ada056468240138026155c6d7401386c6177c72984871cce11341e1841d002619342dd87e1041236ba009c58d09261ae42b48363091a39ec2438e67089a0fc420e84271162177c72984c70786147421b8439133e1f8432885df1ca610e408184c7198e0f0c28f85130a3a14846358c7518c205541ea856d109a3404017849f0112004a226c4871cce163424986b90206123473d85df1ca6131c2b483f106c6219c3cf8c4b1bba11cc29b8155084f357c74241559c0e177c72984c7198e144c28e84391d7a109c22680890ada34040aa8157276e386c1878bac9897040ca2b44378b6616d421b8e52988f1264a034c4185e60afa550c4fb09e231aa2b9c52108d114963bc925487e30fc46f2444b898e527c2e243f186c616341fd83f10ae6112c29245738a3e147429084cb0d72347c24485df1bc2376c24c8c41188e106c61a43f18ae6376c1b187550ec616342098aa10912124c6f086dd07e212646454aa199c216340ac86b88b734fe423a45738b1a177c68f84cb082614960ac8ce088970d8c1fd81190eaa147c0ea81dd0ec614742c685731bd2112c6ed85df1a3e06b40c88a9f15462a8425984ef0a4a2aa433f86dc8ae70d8c1fd87550a3e1d8c2c6848d0dba0fc4625848309323782225c36307f6330c08c851f03aa07746f4844b1bea15cc2438d1f035a37840c88499153d112e1fd87550ec6163433186bd0dba112a2b9c5df1bb6147c28e848d1bd2104c2438de10932131c6234531841222f493688cc87e337d435e8de486c70d8c1f844c9870a048a1f8c51f0a4236321b1c363049638421b1c3f11c4a0fc46cf84c90ae60d8a264c4c90a8a16342ab85b90a6219b601b94828a63147c28e80ff0206120471144c99d8a367c2648cb90cda09246e844c99d8a375402b81e30ec60a8c264831f046d13267628dd525364c9c6cf8531006e0b542ab82731baa15cc1b182831bf2020c10d87e723e6201c12c8537099115ce6ea80571a8514c66ea858d0a6110762c6856b0ae615c46bc8e111d8a375420e853189961ae46b68362883b15cc2b88d791c2210742b58dd51b1e0b541708cb90a6237426bcc24b1b1d32e628f85211b9910762b88573083a38f2628c01f046d1326181830f1c060404155441d9c9a15c42b9856b0992056420e8e110cdb0fc46ea853180ae51ca264c5730ae214c471187630b1a1d546bc86dd1c921af4705875d0a3a132c35c8363025e123c2ef8e8d0e6213242638c51158a13fc65c45318a3e14742c692611c7210762b885731af2392435e85310a6a19b446188070ad6056470883f11baa380c94d8101083935e62b885731af2121c7114d799c9a15c42b985310a6a15ac2c68d8f1af2040c01b81591c220fc46ea929b06060c3c7018e5ba8be0aaa726c5730ae237441248d8e9c73122435c4dcd9c064b1c6e64e238a3e14846f092c71c71384628f852119e24b1c6704e0b8cc615c42b987550ec6163436e94251c79374628f85211c224b1c6e843638a3e14841b14e01847e)) (q (ReplayFast.packedGroup 6 0xa3a867c5b50b6e43ba827c2f306453bfe77f907d209e3ba277fd0cf209e08ec77f50cf9e6608f4867504f848e0904827552d9ece3be411f8ee2a1cb54b487290af047a3dcaa96d52d1dd208fc77f552d849654b2a9bd2f70c394c36a40930caa6b01cc0b35481a5ee54426f8c08b1be14b269649480aa673bec772823f1ed93e767ca823d1f39080e10183c09d433a8411f8eb29f073e541228f82aa6342a4122904aaa5f08ac1ac5529aa520d62822d09b048a4112a96d04f048a42baa95c3012a530c3c17f51c18aae4702a93d0412a463b9c76982431db1548ea91824904763bf2a91d5231e614106820824d0482091c8265041a19a4104122907aa19b092c11e90ccaa4b160c11a5523847e3bc2a90c6470cdd547e788823f1dd95476322866eaa37546c7a08edb047e3bcaa8dd51b21160914821551b847a092c86c55198af2545e2af85aaa1933cb483b823d2191303e1c28c0e8f2b1df43ca54a1897e30f285dc681093d41762cc8597190540f682e8245049640f282ed05d047a42eaa4bcfdd02ae41da9c7c1f5271d1c7e3be871e981f05b45b24b0585661e6242ccb05180a303c6108c27294252bc42c8dd4a71f07dca4b442782de13c42134bb7a71e2edaa8ac77f0775544e25c8c16aa231dfc310526d8eb61d4c93652efa5de187a9b5d36b2469543e0978300aa1b1df49a8550b897e13045fa461d8efe1872a84c159200d541e34086deaa0b1a0437055038efe187497b930caa0312fc55154ffa9fe0e1c1c98a82a9ff2f9c1c28acca9fb09749df4821909e222a1b7d3a910420dbaa7dc38317d953e69d98510a90f05f4a4354f7a9ee0e1c1c98a86a9ef2b4c1c28beca3c316048f054f589f214b2703c7790966381c20e54f39396287aa52c7690ece172413494a5012a079aa78c5090e594bee0fd92faa9df13fc51554ed87162efa97dc0ab09f64beaa75ca1f072a27baa74c12f0365272e4e589cd071a2812a73c5dd27f919e633c82fea9cb0e241c58a9aa9c713cc42b54e187220e2c5e454df8196032458e54dd80720302a6dc39517cd272e1c383931395536646c93d0a9af07d40f589cc903f048440f54d58b7e17caa69c4ef1525440e803910305aa41c2a68c1fd0a5d533e2df94998be2153a38cc8c70e3149563c0925482d31d6ca4c85ef02d24ad270cc7790d2e12cc70c54cda99a0cec1a08a1ca99b065c1a389eea8df0abca37837ca12b013c84a4077807201da228c77308a1532ea65839107262722a65c9d7071e27faa64c5b50f35531e25a8b28964b12fc25c8b24a98b006c01280c0924b00544924fbb9f760ffc7e454c3824a06aa40fc2a5103d53061c48bc8a97f0e245de54bd855e5192705c1771c160df2a5ac67905660beaa52c09929491f063e094b4933312fc26089989337266c25e89c0876f1dec1db54bb952a2f141c68c2aa97313c460054b7870e29fa5eec38517b952d69d38cbe8f834e9c64393a70f8152ce3ad87530a122262183c13b060d52c61c38a7c9e1b3c3425f84b91945521e23f84e8a64b17749924bc7a90e2d8c5e38389152d52be3bc877b184d52b623e84aa958713ec2768ac2a957177460354a98a22120c27454a7872a30c2a52c5c904d1528e6699284a94307dc613549f81a2052c03254958a765252a4ecc2f152e0e345e353d3953613c46125285a7a64a12a4cc679254921e634b887895130e0c1c783911511525e0f58a94a92b14f430954938eea32faa48c4ff09ee31d2a47c38f07222b4aa45ca4b07262ba2a43d48714da0e145a95487871e0e0c5425483871e0e445685475811e02340f3485990b214aaa37c1d7063d517e0a793430645515e35f91b4a8ab48244b1545389f213bc5ba544b864a0c72a1cc68b0e5d051610f8144a8671d4c3b08cc4a85715e42d5542583de0e3c1db4dd18a8a152430948798a3637443778878a7f30cec0cb526d8d1649b29f8c31f063a052c11a4f138ee6048427e8f12a7db223429553e38cca10729dbc1d700fd4e6e24384a6a6e70f8c25352b3807e04ca904c211042a0c72364d2b30d9122860a788a09e2707ac295888d11161f2c9298f1302c52286951920890f321e445053618af216a240fcd8f071a05b440f47998c1a1e629a9c2b706f94d0e10a865f0a9d4ce6159831ea6670bac853532780c20c8a39dc1591fa51b368ee84ac8d931b3439d86c888f711ec253531b88f6487a965c77325954bf606f81e6a4ab07f41c79254a59713e429352c79872130463f48579ba2215c6ea52c38a1a4c7a95dc7790a5d4ae60a78322a53704841ca93a909fa223444587cb24a605840df8426a51f1d4c3b086dc9d8b01b49e74e95a57214b24cfc34f0dbd1a864cf8ec50d4242c20dcc1b91d29205e09081628d430b64176906c874b0e94350881702894a2615782fea4db143c398526582764d32661c13b1985495627d928ea47f1e049474d618ef23582252c697094935860fb8d60a45f1df42974ec5933e3f7a550caa11d8935869eb84bf1ac148a68fe8150a41b12f425f8bf8a413334c8f0c3e30c25476608981e69c9b1df472651cd8e2e1c4c8b647078e0e226a8ddcf731eb210f475950958aea0f82813c16724121b1a7edc14f06413d3e25e93e495e72bcc3f548d587262352344c12102bd06e6a488ed105aa3c920b4c75b0ea61a220b2c1690372) (q (ReplayFast.packedGroup 6 0x23849a280e8ab9f0d3c35486e4ab9b150c2a482c127e14fe61a393f8a6bf05940fa935e8557041c1555495a92a5352ae5c5c3086957265d1832b16b148a691481e6ab8f084c1385429806a086ca1480acab8b157caab85f2ab870d0c61655c186865202aabc5430a7a16a28ecc5470a8216a2748c54b0a8217ca73dc2132aad39ae6698e9b1fb538b61d6814723b237a6354831e9b6b0ac418d4a7385920eac1d6821f14e535b6019818f016534f61c68bbe9a0b0eac1d682f1057517962db85e497070834041878e87e30fc46da43ef8a3e148420483ee87e32e0c96c856f07e2092c11f80371a0a35b46f44b839cd634145c18557283615ba5c1cd3d1cd634145c1941b09952e0e5c1866d1c5939ae69e803507e208f46f48e098afe158c208884a9afb1264a114b83820604045c143f18ade092c11f8d0500260fc47488e091ada0bb432d86bd1cf535b66be84cb1ada34f2704c6470c8a2e0e7048b831cd556fe7ea906f2432419aadec64508ed56ee2b3943eab73010406055b782fa045a91cd3e524725452adac6a7094d56ce31d86e4ab631a0c33a854eab5707fc05e81b087df15f41f74181830256aaacac0392b2956be2b285f2ab5b0d3c22641c78b32071a8ebc1830e020df246cc6a723ad1b1646c86c4ab3b1594ace55ab82fa00a223dc295163910b623c847b279212a43ac86af03ae47742a7842d09d1558eab1854eab530764274533d83064cf237cc6f90dfa153aad3c47918e956962ae871505d254726a9cd530435568e651829f1469071e0398349038d482e6f383da838f1d1c0de81c70e7e482aad0c2951d35140eac5819110922204281559f8b82170c2705591ab22566aacec5c30a9d560e01a889288171084ac1850080f71e24ab6405980b2102c03d5367807a4d9aac5c51b0a2e562aacdc6450a2e146423845018a2e14542805599ab0e565e43487f11179565604980288a031c442805593a3e2561aac8c85f10dd563e6f39586ab1b21d441d44218a36145c2da8420890b146c28c8484ab17021421155898322140aac3c5170a32040c23955858846560e8fa887cab03012c1ed42ab8ca20aaaabdc453080e55eaabfc7130ab21782997c0cf265d49b6106926ca47f07f491f557d875a1aa43b545ed8bd217b2764c1f300da3b22a3dc09d28f555ee031957a8b4316842ce854e93e301b44f8557b8b120fcaa0ac6af0959196e2ae9414895f1aac3b5865b095d55e62b383ce944315fc11b465580da2882329c6550ca61daaa6cc1f90ef653641dd5577824e04b406a52e7824a04ac06a4e1b819e4b9a70bce1b1c2e079a9b5c78126d555d62af85a6a6d707f49b555738d4a1a8c2a747cf86861f3aa4cc5eb293155c63c5835108994fbe0fc93eeaadf1a5c25c86caaadb1a9c36e556b8b4a0622ab4c1f900da4fbe9f780e88f9f01b49ea87cf2469129609e84b909494eb60f993acaacf167cab34e4d80e639329f2c77d27c9559e2d1924e8e5b1e0c3965367881e4d9aab2c34724693e167bc82d91f09558e0128434aac319cc24f555f875a0d6446d88b11b254e6635384ac864f0c9c9cc555d8b0a1daaaadc0cf0ffd556666385a6aaaf0844148555583f24c323ffc5fd0c421ffc140532f8c024dc49978280a863146c1d3860128620a02aa9d3ef01cd55462e5842eaa9f143c39a4ebd829e334c90f8e9b1d7955363458734aa971a0439a55498cfe127aaa3c5a10b3a493a997c85b1005004e009856e876b1dfc99783b4aa8b157c2a185c124ce16a23cec77d0f39113e0e0844ea33346e41ff9198a9ff159c2f94bc1951e2f041c68c1295a30e1c56854bba9fe52eaaa1c77d0ee630ba1b1c55d06c537d62ac8df49bdb00cc6f6529d84c64a72147c5c9051d535e0f994d6a95f1ddca574cc3866e330a23dc6ab08f54cfe300933ea5871bd49614fdb8d663f6a74dc5891d35050e0818142a937157ca4d4ae7874e2b9a09bc13b026d54fe34583008e3f1c7c91755198c4e5462641d53f190555061a48343180d54fe25f8c7caa7b31c463c5539a19645a411f90788fc31f8425f84b9136115e62bc85630b5554de6028bd7070a2acaa2fd45f243d184e2bc8612aa670f8c66943a181f60e82a98c1672a271f3c1d954cf83ae1392a5ad19121ba08fc84743a1853e0e82a1cc1ef29014abe95592af032a092c7c152afaa364abc7ce818f1fbe08f47f65339870a2f52871d533160b54c4125823d21c50e863ad875328720e84a8c8b0508c617c4a9386110ec20844a9285830f32017c99c4b0585361d841d0951921760d642f8868b08c645941e782ff00362c121d0c3a10eb61d4ca1c45838b0608caa59d5372a294bc625a8c18a4eb12d45ff43a1852a0e842df8761217615e4a9c526d8b7a49d446643a18be24d8414a83a12a4e08442c194cf296a08ca1d0c5d305360d641d08407064a1d6c3a98cd31e1a54f42fa926d271e520442c88a1aa2630a242cc77d25e218821d0c5bf0be24d8414a829b06b209b4a9d83250ba61d6c3a985f50d1652cc450873109d6123c17f821505661e6421788590742300c60f8c29181a309c20d88798b2a46821d0c3a110f22f8e0fa948090f332ec5f18c93195e328c63e94af10f121660fb8e412a1a21646165481a9025452a9ec4eb113154ee15792b6aa731184309461b8efa186c296428f8b06) (ReplayFast.packedGroup 6 0xf6632285710ab2126435e847510c2217c3c988c328fd029e2d9847f0906012400b803304120bb445e80a70fce1fb41fc88b5079e158c1ec85d922721914260865a87b30f0c2b883fb0b7244ba106c5b30ab211fc24183c3009210f4833906920ca040c322849902b2027423a8ed720a647c4a0d820d0b6e14e42b8906c814f16cc23f84830786012400b820905da22f43f387ed0fd2217c45a879307b217640818645014e16e41eb84748bb347a489943d98ab20f0c2b885b907b244ba2dcc5590c8a1764a8e45b388fe1234024913b02b23c942098e8c88ff10fc2d991410ad2211423f45b3887e1564670847f0ac641ac89e82ed117a15c43f687e9116a1e4c89b83fb07b31af469a4049887e16cc0248483108901262d98d750b661e9c024804b087e44dc834848d014e44ea024c7a7223a0f6421f843d0f4e37e42d980490b7137e629e85431b56101c1e7801507e6114c8934daba23e123489147a782b216ca2dcc53d0a86101c1e79065002a1e9a2d9c43f07b214f423f8483091a16cc21e856d1e363c647928f1d078e040c02685cf0ab219141e791fb1e06104478b820d1e4212642b885b888ff15b478f43d9887e11fc1ec856d1b563c7c2418f1a9b570f6467084831aeb05648974ce1887e21160ac913687b311fc21e843f02060f648948435086615b4262844908a63c7c88f91370aa3012c1fe84990aa10f66081847f087a123442283f919c215b420884071e4a3c7478c8f211e2e19142198571093211241ec847499c321141fc848d020610f421f8df9009633843228d75224e36ac21a84330ae2131422483dd1bce56f26bac103093235d423a8de7284537e64228407114f056488e4845891a11fc1e7804d114e10f46fc8049225a21148914049887a029c02481592182449cabd911c9bf341944229062914f040c21e804b19c2029c83288a720d13386025912d2276229e21a843309320ff426284490aa3482c239447f887a10fc2a085690ac60f341e4847f005201142a8912d2286338421a843328ce44d42628449224644ec08183fb093251b22a8c3cd0a8211fc01480450792158c21e843f0aa237e445e87e7106e229c2419129227a44dc6fe843307f6383a453c3c90ac64494899843328ce112488d912f07f6229a6fed12928ce447a6fccdfd20cd15461e6854108fe00a402283c90ac615a408c843d08da029c83284350866519c26284491c2d029e08183c70066082417688bd1bf2029c3f3447f8792158c2b485510a7600cc21e843f08fe3814893912520ca44ac714d12d0c8a1af4176865a9c0b007c07f8119086a10cc26295b7089205241fa8e171c0a44d489d914322460fec2b8849928d5385e836906920c6419cadf83fb0ae212641ecc3d910c1381617688bd0fce1fb43f4885f116a1e4cade9133225e446c35e83fb0ae234d223fc48308fe10d48944ce1a25a33848a04dfda0d633848324de3880e447a6d5c411227135d61fc8411080e44f4895912119c210cc21a804b2266112426281030932482c23b43d990720f6269ad47d0ce1332616b82e905da3fda5e3cbc705aa0b9c88c4bc7a0460b3c8024b55a60e039253dc13b286e330a539c1ed01564882530c385261d0e7e1979480844b05b41c6819a810f38a40e981db073e35d41128a4f010e064c2468e76949f12340d7408794c2293c043875f07561d5c1d783a91496298c539873314d6174c2f781fd0f022f1c2fe935094e712341124a61873e35d41738daa949f0894246839f1aea021c1d581d303b60ea473b81af0326224e5308a8929ca29ea112c39f1aea021c1d583ad075e3a1c1758dab006e1574449821b0fce1fb43f888b5149e3a043898df516aa257c5a48ae91cc6510c70281010c8e0d7c1124a4f873e35d474382eb112609bc52748939b560e7c6ba8e8705d61d7c3ab87050e62224c2418e62949f0e7c6ba80870756074c0ed83a9284e34d21cfcdab09260e7a112c2251bf90e7e74383ab010e0eb49ce8e05059e0b243af8757075e0e7c2478e76873f13ac38a87311692087c5744087859207840f281d303b6293c70280871aea0bc45398daa810f36ac5278e052886398c0438e771c52064c08182c5059207840f281d303b600dc09187c311925694743839f14e708ec70b4087810e38a2449c64514e5021e2468a4f1c0a510c7318e87058a3324164848f1aea36ac180855d006e224c192808694e7157401b94130cdd021e11f8086949f36ac15195e51bc639dc0e98e291c9e37f41af83ab03b60ebc6ba81af032629cc5274de38926378c01881191cee1d5c7148e4f1bfa0d7c151875f07560ea474382fb0e621c541928bcb17ce1e049af4de39cee074c71482c5059207840f281db0476385c17b8e870c8e224c2ae8de29c9f393c01a826b1a69393e1d783ab1a3a393c13694451d01579e0428195087602caa22ce2905460b14a228e772bcb123424782feabc7038415055e1812651329bac51f26e9577e32c82c2abbb14fc2f955db82fa11fc27155d9851208d2a46c1030cda0b9c299948c81cb03940dd80ea96cb1dd40b784f716c9575e276841b17314bb606592ed0b752e662968b9909a51d063a0836cabab090412286caa6a71bec9a955d38dee49e2a73c77129cd4bbe97792dcab5b1e2cad655d182f21434921826f03614d1610f80c90bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x3c441af8f209987332449a821527ae24c417d82f90d1625241c68cc2a7af332449a8389071624647fe8948833308543318199059a0bf617d893083330c940cc8663042a522449882ff06a20d2c08c82fd1265330e097891885fb04ec4a28cc9126a00842a085470426006c14d88ff00ea01b4a4e87c71022330c9eb835f1daa08fc17e8f10a93b07cc036815ea913066417482d305363fd647f82150042006c03a806d1dad066614d819912620854010821100363fd416b90bd047a01d478a4ff591fe008400d807500da3b6a0ccc1991232198c10a87d5825e0bfa0ccc19905361d0601085410422151c00d80752a360bf614e85a88333198c1958931024224fc0cc84fb1271066649f81f10cc60cac664893502da06643e888190faa204c4988cc9126a05b40c38027003604cc17e8325069e24cc09d82a50e820c2a195c21506a20bea17ec2150422202417e893312620cac15281211fe93b1627e893e999308541098cc906f207341bd874f249608440eb8759064624cc1a88945053623fc762893e99930854109912f123224c40908cc8978f08545e3908e99930854109912f256e0de40e681d903ba52744a48cc9123224c41ca8381127a13dca44549d8752006c902548da1ba423c11e8f44a91340742469022999324644988395042a009c00d8133024233247ec438183060e02a3fc21504264ada305c60b052151f63bd93eea8e31654a3553e7998a1b8c3548352a0030d2c226437d8eb21d44800837ca73b4e749f353df90f64b1417f40b58ef202d2363c69902761f2c40988d302c6330c363811927bd51b633f87592ace127aa35c1fd0bf61b9aa33c24504964122a2fc093266d01e601e8078a8bb0e4455b544589fa177a823c245208d50de37d86ff0b4150be1c68b668e0307c40f781ed14310e0610a82130e020e02a13c63704e1508e0c7948ca82707d41d946e78efe1b9aa02c55f0be54ff63dc93fc998b1e2466253fd905e0eca9f0c7832a0d4eee3ad8730a7571e2c226539da3be20d298dc5dd0ffd4c3e3548320a60f1dcc29552fd8dee4a92978c26b277d4b963ac8730a59f07d4a8a4331866248d2476c20102ee23b2213c121084d4af61a087cb11a6058c17586c6a5770cf41a48196a57307ec967469d8d3a3632413c2af05f1113e42d88270836113c98b4719871a4af2194c719111505161948144855b1944156527d88c611ac905c0d308b947ee3ba93eea3d31dfc3114a6f87264eac53793c2a38b07cc0369344a27b02ac326513583de05bc0cc51338dd61dd438e513183ba1daa404c6a906390ab6083835f055a202493e512f82ee0de2896c2090ab616d49f0821aa2571eac8fa85c4a06718dc2f94e7785d20b9c8194a899cee2a22894c7832a09449e0fa83432a2944963ac872ea24713b442b512183f6039a88fc0c9223b07ec9dd852ca23717f442c50c199922f1a832c77720c9419e3dc888f0a59419606585fb0b2a4b92831c317046d414e0fd88589f3b04f425a934c9f073e0c1258f9ca00b174c3105001839a492a7ffd0e521c61c5ca8d4ffd84020f027fdc7771d9316547644ff9855e0bea7f2c38d27f93c6e0558dee9e2f075c0e781ae9d2b03748e248ed86fe0de43a788ed08993a3617490688f9f12d43e74e878b4a01ea740c5dd10b139de1c988929513224c544942e9cc7398c1748bc69cc7398c7f182d31fa9398e16882eb20dd2d4e5a98b6317360e1c91f4e4f8e521c943b54e29898212fc5b64e2583e213c474a4e17a6761442707c5bf0b821daa702d47525f937f61f486b328bd37e617182db23112fae35493f295a31e0c3724a85a93a2b44542839317d52b461c28ad09bc714f4a024daba5e2309a6c5c115243d16162c2832f06562d8a6bac6a7295934d63b087530dc919ce339867d0a9d338671291b695431e2cae748a7872a2f2a452c78728e116165a3833b174d0fde2c286a707ed135626a8510912f521c28840af810a02ba425cfdf05a241b2422c3e92636153a420c2731d35096e1af945d04b51fa639595ae8f4f1a9c255479389f621622ecc87703821342201d22f111a210420145d5ab6255b22dcc1fb257514e635992b889af5224a11447f88ca0a7c23143d98b96135c21a4097812e115c218420d8c7616ba024c43f07b2083423f843f00920f64106853920063f542b1823d1fca16ce2bf884a8a7311fc801941b1d7d11fe8b2848f0ac644f2106c20d009210fc29c847f091e0fec89b45398aa640042468483200a3ffc7fe83fb002111fe2a98493091e12248a09137002244c21ecc41107f20834024843f07b2400c8008fff0aa611fc7fe8011091a401223fc049087e120c80043d988220fe4106843f0926123c8a0913d226e156400884892261004624c857107861af432283d9002200341ef883b106e20e445a88a5112e1754333420d809210f421f820d080e11fa106c20d014e11fe7fc848f223d0836894848f1ff5029ea338453079e005400b8d8b07e5012621e8049002e029c106847f079e158c8909467225511fe208840722410836053820d0826101c4538f16841b10fc21e8049002e029c106803302320f3c2b4853928ce36ac88e9063154211fa29cc033224e38a4832447f8d7a191432d420d841a0f3c6fe84832236519c892420d841a120c6f1420d880e446a053c0a70419) (ReplayFast.packedGroup 6 0x12d49a289b70a7225c2177c69d053a23cc1088935122607ec3a089bb070225ec17791d9127e1b1c38b838d09d64394496826f1b190bbe10a891912ba01b419e838b1e2a0bbc152896c8e8307ec07580c90a2a08542a082110a8e13bc36385a912322574036833d0e823bc4404821f12d91d064ae85470a8216a407583a7042a009c00d9247069e06e44b68119026604ec9d8874102e225ea363c773042a0844109893f2a4e1b1c4ae838b072a25ec897892c8d8f0c9448c834b138a25b425f86c727d924d6479869d126a3b1407585fd03ee3a044844ec589f2242249ac0eb0bfa1dcc10880c903f64d6c96e84eb1cf6028491080e70ba61eec7ff88bf126939ee07580c90bfa084c13885d30c420cac45f4d8d84024b02664c5d3014209c2661c34f10112f1e1088213216e08f482b4b65a98a09c2537c21504264f5a479c91100da0a744e18a6f16ca256448c89c11222008400d89bf0ee201d40f991d911e52d9610a821307160e544bc912f125523ce1089527064a03ac10a859511e63bf44d8821f0a7225aa537c9110042084400d829d00da252403a8ef29293244403680210036252403a8eda929303ac010801b043e08ec11e896b00ea0bbe2a08547127e3c9c1a785a881d703ac14a82ee928b090482449418b2a188a49fc2112a35246610a8351123124f6342807a8fc308541088539127a0d343f0493d842a084429c88090fc124ee14b846892730c9410a82fb0d02236a49bc0210a8208442a3801b2ae216a41b649338cfe1b8a177c0eb05de24cc23449358b1a188a499c29701d524c60b692fa92331a1417d48ff931e12d44c348e981964fba472c92b070a25e246fc907120a0e1447e48d58c3a4bdc38548d183ea0d0c373482b83f2545240fc3450b2a1b9a38dcf831d423a7a34ec021003601d2195c7bb16f50bf61a1956885df03743088e7a81d703ac49f41998bde09c414f94c481d703ac48c82ef033224dc109878105fa2524a3f87850bde24d413880a1181e13ac27887330dea24f217ec199126e1e04075891903de0854109839309fa0bf449a838106f624f43748b6526ae02842e995c685fb066449b80eb123207bc17e80a1181d0596090806d02c903ae49f80eb09d60bbc49c84f909da252449e87850bde1bd439940eb8e8224d41778199126e0a7c47f81f9127e0bf40508199126e07e43c0852d111e1ee417782110bbe03ac192863b20810bf61778199126e571c2e985ef12920e1c376935685df0854177832b28fe24d434e891905fa1c6c40f87d51261207e17e8199126e0e0c91f893e901f463484482d722250bf610a82fc8e3724fc195869d123224e42758941033224dc0fe84ed127a1bd40bc930510f656ac49d894511fe12cc91c469d865651fc49a8199126e0e140cc893712720c7449f432b85de066449b8949065624641c9869d1262203c41888290fb2206440f893d070224d46c7871b02320b645e3481f833224dc0b784f714dd1a764a48199126e0cac48c839303de0bbc10a869d11aa20c43ec82ff02321c6c49a8381127a13dc89a471b833224dc76292be8d3b066449b821504220c941a3832f103e2512195c2ef042a0cac17ec32505fa066419c893686570cac41588c7128225240cc89370e8224d41c3893929ce13e449f432b9292066449b8741126a0e1c385894085df066449b82ef12920cac1c9838712321d0449a432b92820bbc19589490cc6066449b877f0d3a24643a08935222e1bb438d88e910661c2c10a8325025e0be240fc80912651a7617789490cc6066449b869d127a234440f469d833224dc4a082ef1292198c3bf8381126a1bb4762869c91a323a44198d8c86570cac49f481f89ee44ca195c199126e252449883910cc60cac48c8741126a1bb4407882b118e49fc27c8938901f06649e189368e830854109912e8657066449b932d12910c7627d929685df0bbc0cc82a085df0bbc108854701f64924a8d42ef833224dc10a8213256e24d41c1868b126106660cc829d05dd066614d831d1266330c0cc8cc9126a085488c82a512620cac3a042ef92820bbc4a4831d12661a2c33f8f2112610db603a951a85df234418e89331986066466489350dda207c48c8201053a25043b891170e36239446f880f10324f6449882a505de4e7c1b68119127a05ac28581aea7b3330c40f8919053a25043b88199199224d437691170e36239414d88ff03e6234418e89332ae2251436384bf127d445e2ee8938903f332449a86ed11a2330c0cc881f118e0a744a08ec524fd234618e83331265207e468831d1266330c0cc80210422006c88b881f12620d444a2829b0ede4f6403a858d2a35207e0f5831d1266332449a8ec5103d445e661802100360a6c47f807500da3c9a813c2150a82151c88a91170c6216a218ec215042214e449d831d069e251425c8cc30042006c14d88ff00ea01b479e431d842a084418e831b0ea23fd60e7924a9e43332449a8945054a330c10a86150b2a476488a4cc3853a250414d88ff19860c940cc8215042207cc0368f21126614e41a7893b128a1a5c09e84b90eee409a790ccc9126a5224498802100360a6c03a88ff00da330c0cc821504220c0c15283571e4a3fd477786d9047e3c82a44ccc306a225146648935042a0084109801b05360a7447f807512824764036859527af)) (q (ReplayFast.packedGroup 6 0x85495b8211036e248448f8383147224743f08e41064a0d14404892e836f084c17785ef019a085495b83b1070a0e3c4b0894d147226bc3f08e34819b06dc13a80cd123e09e44b1831d12c909e610a821305de4adc4b0891f02da0a6c14e890312da1df497d8964819b09d413b821504260bbc95b80eb04220334490827912e60a6c14e890512f64d1410f91f70496410a13cc21504260bbc95b8f82819b09d413b8515033203ac1d3821504220aa485e8369054a03342fe82790e1a4c0c3c988308e1b008400d8cc31322257414d8919127d033610a8211055242f40cc836901d609d413b8515074e0334386828110061e4e09d81ca8e1b09d413b82ef01d6032420e85d30bde15dc2ff88fd0f26244a2ffc29b178d15de4c0829b1211107610982a791e609c2066c21504220aa485e82a7033203ac1298275004a084c00d841d01920334819821120860bbc10385d30bde09bc7888f9b006a0c7447c870c883b4c0c92c82808553087c075427783fa07ec0f88923053623f213ac1b712d60664075821504260bbc95b897904a624ac13a827704aa23ec38280210422006c137821f217a410c86d82a9054e0a9420e8d091de510762ad80eb043e081c125803104361f9c3f5878f0fca22b4066804b0bfe1a7c2f08d9f100a15da13bc0eb0422087c7cd427585de03ac10980a104e2174c2f789a1137e02ac2fe891105364cc44c741b78332085410982ef256e03ac4a481b7131e25e449581ef04ee244414f89bf0bfa1dfc5308831106609d405082710ba6540c2c6859513820dae354954884eb268410a82110a7226c428c81ef04260bbc95b897902da03ac1d38c0f09d613d44dc86f510f6270434b88a306d642f47d1827504de107213bc1b71292263c49589a1042a084c17792b712f20664075821101c202aca628f9b04e209dc2f789bf132a298220ec2ef01d60e9c10a82110fb2072c0cd8135134d06de4a4841d042a084c17792b7036e25d40b68926836f085410982ef256e26743c081c1036e0384a629335252e09c4055843f0bde3c424cec97302da248a0dbc1b7033203ac10a8211133a05b41b4892311fa418485e829f04ee24b411d823f0dcd267610a821305de4adc490831d12e510764a480eb004a084c00d841d01922674483829f20922f1a4cec0eb083a032401282130036267447e829f20923c424cec41d260620a43c08515063a08440cc80eb04ea085485e82790a72084c17792b7074e09cc0138547003625d44ce836b11361a4434b93f1134a0d34099895502423fa27c1c31d12e93c460fe8f1101d526de49184fb130110764a482ef01d609cc109841d136e0a8251cc2ef01d609cc10a854709d64dfc39a93f10fa31a2c51c441d8a2a252410a82110a720bbc07583a7053e1f442e98bc703fa4c0c416883111a6072c09a831b06460c943a887590d524a5c27587310cc6107427d8f11925a3c162fe930c883b267420e89a4978f03ac4918991130207c44e147d1853e14544a482ef01d60e9c10a85410422151c1098271014203c4a8d85a910121aa43a0924706461cd409a84eb0f421f44414819b2606248a4d3c32309d64dfa4a4c02100360e0414d829d127f01d48ec893e8f3b0bbc10a89a68333066414e8199042a084c17792b70042006c14d879d12f224ac4df89490712256448c8075178e27048ec85951e2125261088213129242da3cec199042a084c17792b701d60a6c782897b120a17f43be927724ae22dc802879c9e0b008400d807501d61504108854704262f1c7768ed51e0e087c11f823b14de3c142d4834f12322d925e3c0eb042a1504108854704262f1c81e85a912320e045b2821f216a0a94036890096cb247c1c4894a8f3b066414d821316c9066607580250426006c0cc8923131e07c46618991130217f427d904910b1066610982ef03321e747c18385070624740128213003624b47cf90498ba640cea2682709f3f03ac2fe892b0f0207f4a409351065a1f8448f4f838426415c10a90e9042242dc07582730a82151c66182a1178e08ec11f8f0721da43d407885a9248e3e7c35b90f7006a3b1616b94169987084c0cc82ee938717f43c9479d842a084c17792b712f2085410982ef256e24843ce80eb04e60a8410982ef136f17bc5b249af842a084491a9565064a20244be479d842a084c17792b712e603ac14f897b12ea17f40f884fb24e61e742ef888904864ca24d3c68b05f5265641788bb10621eec07582132a2233246e649358a32145c4d7491781f6546a3a0c1f503ee263a177c9a705de1d0431b8213053e09c405094c5126a270c4db8917132924d605080eb0eea24d44ca891709f2376c48449959d8a4a5a177c2ef004a084c00d8995134e18dc138944d131e1dcc66189c6934f0bbc07582730a82152c10982a10be603dc13849178f0203ac14f89a709f2245c790c0c905f9269e4d3838712e93b163c081fd01d60284762838724c62412762c0eb24c6245a661c4f91301271e07580a1017a447c48349b78f0203ac05e8ddb122d24d6075893512f1038e03680e292e304bc1ad4935a6f224423a0c2130e8209c410a821306f205dc479c025003651323a0c5410a9640ca363c1ef26ad0bbe14d82ee8d3b0a9485e4381842a084466142ef81d6085410888f3053a0bbc48b89c703f61df49ad93e500da) (q (ReplayFast.packedGroup 6 0x38e10a82110a720cac0db89870a320cc407583090192038c1d38021003601d40f9806d027a0cdc3d087c711fe059a19bc21504260d941b08f0286630c9410a821106660d244b1880913250cae1a1830901d604fc109832b246a20c43dd8dcd0142509a195c30901d60bbc09f8213065625ac10f85ef04e202846e6832d83f21ecc3dc9257105e238439e83ba865704fc071830905de1e1406685ef24860cac0b889b8865708541088539126a07e407580c905de0e9c10985ef04e202849da8215042214e409e89b0861306dc07182ef027e1e1406680eb0a9a15042a58547120e0e0c48085ef2486558c484890f0612087c4818343122213b43f08e408613242410a85410422006c195835f061242fa195c9090a820844109801b21720c2620d890b08be0f3a071c13f053a085410982ef256e038c4be8905027e25cc154c2ef042a084c95b82190f7220bc154923512f10aa610a8211064a0cb440489608433084c17780eb0bde09c40508dcc836f0a7409f40e3827e085410982ef256e038c3bd829d12e5038e10c821504260bbc95b8905027e06dc07189608433033410a821305de4adc19283471ffa25ca071c21504260bbc95b82110a7225dc34b813d0a3208643c280cd01c62534800897329b2198c3ea40e3843207cc07580c9019a085410982ef256e0e9c95e87b7105a1ea4287816b077625cc10081b10142038a0dbc6b7066e06da10cc21504260bbc95b84bf12f106de181821504260bbc95b8905027e03ac0108211003601d4036821f1de20a741ac413f854e04fc0ccc0eb042a084c17792b7120a03244bd819912c208646cf4199819a085410982ef256e084429c95ad12ee3fec4be413f85de0334153878704025744010801b027e400448c807523b206641548903036e25ba154c0eb0bfa0e9c10f8279121e245428b86ef175509e68e280ea84ef032447082198656200a0ccc021003601d407583a7122626ec4b689c50192145c0b881f314f60d7c0cc413f85de03341538ffd064a1e1c10095d101d60e9c10a821104ee04fc48989bb0192145c0b8821912da14e4ad689b3138a12e409e81f300da4e2a10cc0eb042a008410885470036086209fc2a705de03347fe87870402574413b80eb042a00841088547003604fc48786ef042e240c10cc2a5043e40fc17490c5248e430c12580751ddd085e06682ef0f0e0804ae8890f0a2e03ac2fe8ffd064a0e9c10a82110a7256b4486891509721a5c3bb8595113904fe1538277027e1adc8ec8021003601d40db413f83e6033417787870402574409f821701d603241d38215042226f44b7851702e214e44da813d0fbe2dea10bc0cd05de1e1c10095d1027e03acad6814192d225943d2896a827f03ac064854d0a8e15042a5956305de03347fe832503e60a9407583a7042a081c1088213043e367c6e590b5207e42fc400880304aa094c1b28219042e0f1440981cb0612050409f869f0d3648ca13bc0eb120203244ae82ef019a0a9c7fe832504ee252c6cf8801102609e2153c0eb04e60a8213cc0eb043e0384010801b00ea06641af830684ef2574070802100360e0403a91d9032e06de036859514dd066607582110426087c0368eec819b085410982ef256e03ac1d38211033203340db8279053609dc4bc892b12220d941af81ed0712087c06489591b96246453d89c084ef0a9c13b851504f20a6c66181b7019a066410a821305de4adc07583a712f624b4489836506be0e24064895d123229ec4e242a7883a1df407585fd04ee09e41d880cd0ba621641538577124e065491042a784ee09e414d80eb0bfa174c42c826f0efa13ec73d88fc84f309e44c78cc31322084c13b82a701d617f42e989b710b109e666181b7019a085410982ef256e03ac472827704f209c42e982a9125a0c762fe839e855303ac1c2897b138625d213cc21504260bbc95b80cd11ca06dc13c8385042a084c17792b712ea13ec19685de84f303dc066821504260bbc95b8921070624740758cc3125a17f447280a1036e237c13789950c9a0cc4275954b125d09d641887bb1b9906de066821504260bbc95b80eb074e08440db827904ea0a742f7829f12c6248c4b9899d120e14e41c480c9130e254451c87e105520d344c9813d11ed0aa6177821528aa0be417d849126fd09e60db80cd042a084c17792b712f224ac4b5898f07120aa44ac4275836e033410a821305de4adc13a827912f625b44c8838912ba0aa61a5879c84f306dc066821504260bbc95b8025003609e415488df209217fa154c0eb04e6578a13cc77d036e09d413b80cd042a084c17792b701d60a6c13c896112062d949ad891927ca12fc4b74279842a0084108801b0a720e0403a91d904f224141c495270696240213cc77d01d64d6c96e93e509f6375a13ac2150422248c48f892d07020a6c29c877d125e23f47648928836f03340cc821504260bbc95b80eb074e0844472851504ee1e040db82751242247c4968367070617f448e87e1245e222444a889b10661a44a25923484eb085410982ef256e033447281b70f0209dc0758385071e25844bd894d0bfa1f8413a85d326a109d610a821305de4adc0668385071e25343f088e504e209d4275954c84eb0284075897b07620854108864d1c82237c19280f110124764a9341b784260bbc2f783b1019a) (ReplayFast.packedGroup 6 0x17b6009851d0a96320463a84f71561152e2658ab709de2aba265c4f109fa31ea232c0130a3a08e64008b7c82ab004c28e8dce802711942908463082208e40aa854b08761194009852108c6101c6af8d28802708e40aa854b08761194290801308c6104c6af8cce802715bc26582450025132e11c81550a9610ec2b787550ec617b435c84890dba132c125851f0a3a370c6d486bd098e327a2f6c23902aa152c21d81590997357c69c42398996055628e852104720554217454b88ca14842a58462899711942908d730995152e3b3856e88cb1474290854b085e17b431d856f0c6e132c07b84650ecf104c67a824b1b4517b62f685210a3a152c21786371ce2132a2f6c6370c7615bc21c84131a1a092c6de454b8ece150c2a4854b0bd91d9e3b3875d02aa174413584cb8996351c21d8e5e899710fc21c8d2c82ab14f42a1851d0a4233f492e8431002e00741e7926907f20554265843f1a52352c6998559082215bc0088d38899713ac6a384110996046424a415589d607540ee8493035a23547428d871ce6351c72384990322055246ac43f1a7234642b68159199d0f561ea8154916313e42ef48a38492091c8dd42ef91620bba44ec773269d2266a588a8a86fb0d2c1be946f063e1d3c7fa486b802e485a01cc03926ed207674d8cd2901312d47a445bd8b7a44acaf3425b8c8e156438985b70cde230c8f9880704b520160c682c2889f113c0a484a89003514c5bb84f317151f863ba8dda8fbf17f41d247a989f24a5a3d2c7710bba50023cec77d0c451e4e27d913c8f2311e42544397872e47d48f3405d80c201723a0c0ab24891c3627c92728d5745ec21c918a8d3f1e1c44c469d973e10d42e587328d37225441995648c9b16949f345ff862e1ad22e2d08f05b24182183c81d10260c1a06dc0db0051160605f80b923b915de23c93b30a124eda2a6c16f03e22e62286c1fb25bd113e2538cd30d560afa20ed43d07b90ede27985fb089d0e9627c8e80873f1604aae438187164e7a1b6c4cd032d0da67c28f9886cf48442e695b086cb1e444578c4286c30cb441a4337a07a547c76a433183ea54c2195c6851d0d0bbe1648db70486364a155c1db22610aa63b8886a854f07e41dd4279868a51c212ac5fd23d1094e1d88a8884431bd4a7840cd819a548a10cc78129a1085e04995b8838f13040e34207828e36d20ddc6a32ac106de3c09542814f101c0534199821a341206ac27301d603520a0c1f1253504de1078136827f0e5478940e38a320e92066c247219902b61c194e4804f05cca6140259ede056481b4021804e009414f80e30042084431d845f00f2546a012c02701c6033417780eb004a152c109843325860a7c2f7829d04e202840568199027e24240a08980827f04fc07180eb224613b494b8984833303ac4c5890f02831e046ed40ad804e0bbc2f780cd0a96009421992c3134226a44dc80cd05de106c28780e3042a443c84182ef0e6a124c345901705aa2562013c2ef019a050419592c3017a06dc070813f01c6061c075854d042a009c1088213040e42dc85e90431f36434c12a8253006a02b43d5880723ea066429c82170902476486a82ab0b8a0b5416b90d71fd21244a5a41998282081c06680bd042609c42e981b7033203ac4b1896d12ca1dfc3ff81bb0661081e17780cd02820cac96181b701c6150400d8207210608644b289690836259c23083ce8433038c0a080cd017a084410b91d9122d081e0758221019a050405e821304e2174c177832b258606dc0cc80e1027e038c0c3854d042a009c1038211047608fc10c8539042e12048ec9027230643d47db83c7020e094c01a9402843303ac4b1896d0bfa235210bc0cd05de085410886a90646143c8e741b7827e03ac0db82530282038407180cd030e0bbc10a82110a8e02f410f90bd20863e6c15294290aae157486c924921b906de07180eb0422084c10f90b683330a6c0a0c141019a0a9c09f80e301d60854108893712ba06dc0cc896c836f0a9c07180cd0042084400d95ad23b20db20a0c0cd054e038c010801b028256b449f414185de033415380eb036e08043c395d1027e050413c81b7827e033417782a704021e1cae8890f0dde244c07180eb042a084449b82171202240c0ccc21f0d3904fe10a821305de4adc09f890501c6066414e897303f2086415487b912fa20bc1a283b68333084c10a82ef256e06dc05080eb027e241406480e312f64ffc0cc41b7842a084c17792b7027e241407180eb04e2174c2f7897b0bfa55540ccc19912e504fe10a821305de4adc4bc80eb042a084c17792b7053e25ec14d89730bfa033407181fd252e4c3427585d3017a4ba40d940e381c6033410a821305de4adc14d829f017a09c40db832b25860cdc198897b132226ec1c1895d027e374c4df4331819a02f4177832b2586084c13885d3053603ac2fe833101d617f42e995c0866f06dc06680e3017a0bbc10982710ba60a7c14d80e1042a4adc07589750aee268c1c185fd290204fc4aa4331931e262c276885886570bbc066854d0a82152c2a391cb2ac60c2628695aa836f038c14d8740827f0334177821504220c9417d872b1272473c18d40e3861206dc177813f0f0a033407582130656038c4b1821f0bde09c492189811316263c05080eb019207ec27680e7138e1ecc39e925711c1)))) (q (q (ReplayFast.packedGroup 6 0xbfa680cc9726e22cd267ed50b185133ee5f7936b187127160f989d0938327144e04cf5803e116c06f4cf18d5a0c8a670c5d10a9d337e23e84a899bb2c9459946cb8eee1b2a3b7c7790ede32f266bc09308b9333e3b087530dc1331e6c587c8998715f4a0a4c718eb231c264fc4a90d6931eeab986dc98f313f4a694c75896e328a638c5d10d5931ae32993ae8c07180cad89432936b00744da46bf9f921afc7e5491f8f16247a626c3e308d100be0178196983b197c1184c0f83fe06b25e3c1591e652ebe356856e937741f44dd901097571aa41a693e0973f1e0c47f4b75913e08da5b5c20506b20c540f3444f836a113a5b2c117005129be5378c2a958f170437d854e95134dd4357854e94f713f45334a6f896a3072530c3e90b1528e67dd8eae94533f1c3618fcc938f4a1c67049c5a5063a740ad8eae93873ec47d484391f5927069418ea4937f3eac35e8fae8d5b1ac4356854e89cf060427349bd8b9615ba4ddc2d5221526e636886d70add26de20083fb1d5126d60118150805f2e140178b92936719648e948d591aa2fd24d7c9af13664644360918693671afc3619188936355cc36f49afa29e452c35e914693531cc43ac858b249d269e4ca875927c126962c3906293473b0c0ad8f3c93433c9ca849146933f087416486590632243c2a7499d869a1b8a4cac68113271e0c397499183b207440d7498f8eb21d3c36f498b834e06840f34987aa520d6a4c2c2b5005126068a782ed200d25f62b3943a8f8b55cc3e2497b8e4e194a4bcc45d08d125de1878cde85cb0b94847497583121b8c2b2957292e703d407681e692df07fc0bb81ac92db38a40cb496b87421f124b4c2650ba1259e37c84e092cb1b642d6835b06b215ec8274963a7ea34724b0d1dd095102be01a80ae92bb5634261454bab62152a4acce1317061eaa4aac2ed2311254632c82be929b12dc653462b8c5650aa4a5c29d06a9252637c84e686ef0ddc134493f8dea06123dfc3ab286e15ba225c103032200cc22587bf024524e604283f0926f3e1c83c81911fad05fe0bf893582f600a2497c09b086924b60a381168dfb12f49b5469b8d363a22201c1f700e6100a2e2d0c10b8a3f62214c4290dfa56a422e437d855e0df2495c0d50521197e02f805b03cd0b6614d8358822b045432f946881130b6404449298dee1cc2491d1dd025a312a490c09903cd247e354899e8d1307bc19d8688923b08049664919886610c42e584e4922f079c5c08754922b1a9c372405d80ba24540ae81591fad245676c815b1d710176a4b8ee28027004c02e491380264dda01cc01300710e7e009839e86cf004c1b3491180263812487c0131c1d24360098e4e9217004c91449098026577a483c0131c5912be00984ae90cf004c433490580265562481c01328e9194e00986529203004caa248ff802655f247ec013198d0146009805091f7004ca4d46598026196247cc013278123ce009938091c7004c9b748cf802648ea459c01311c5227e00992988e6f004c39b48998026499a3e2c01324d51eb600992108ed7004c90d475580264812384c01323f915be009876a83cf004c0f3454baae61b82290c013033a481228fc01300ba0fca28ecac70a95004e0098521082639821f8d2db006a1c221f7c3f9041905562a2853f0b55004e00981551a0222646d741559a0236bc290824b113d004e28f875519ba157400983f1091e120c66b8cfb006e1914081851d08ea12646788e1107de05542b7451d8f5a004c1f8851d10d2217c3e288c3244654740c387050a211d5600983f1091a344a32dc16f1c49147e28f865b0ea91d8e14182708eab22640ac8d508bdb14fc2d4451f91661d543b188cf0bda1b74342851e91ab12d45f8451f8f5a147c5b584b516d9233e29088ce916714841fc8401113f233c2b74899849610442b7487b8c8a371a406c3c529911eb63d68013091a0fc23d6c7ad1b8638c4173865b1b111eb63d68d9905da196c6b247ad85d20bac32d8d5085030fec140475d802a4e3232dc013091e0fc2225d1f510be112a140c4990502379ca0345ed8a3e4a122b9c29f00f9144e2bf85aa88cb058c62c43d58db20832193c29105410a0624c900a83c700d432d41dd8aba0b5ca9041d5a82222ca0e5c66f0a6e03e20b8c8991551058e25a84bd1899055610e8e01048a3372009c4eb002605c40b181cb0eba1d5439886630e6614742908229101a07540ee887b03c623cc0d783d502aa1ae463841e38a3e147463588f916e9072e3ae851f11a9058e0b8801309d607540ee851d0a961eb40d78119096a07dc09e81cb02c61f2c446922f18ee0a7410c88de8397147400981710a9620342328755064a0cec22688de82e3004c275875d03aa07740b88bd5039617b497881b083971d743aa81dd251a09b43994171802620345bb81cb02e228aa0e5c51d18ea1bbc2908c630a3e31b40f18763053e0a5414d8c7d162a300c2fd80cf07061dfc19c83270e162ebc414925710320a049d0922a82e3004c2908c630196147463a8171074620345bb851f18da144c2b9829d18060e0c0fc8339076620c409e81ca8ae703842b9480d89d607540ee889f101a17b247cc6630cfe1ae463c48f7a9722a32479c48b1ca6131c73348e5946213bc51448df980213bc60448d590f6375a3b3c13d27ed1ae60fb83411c0d) (ReplayFast.packedGroup 6 0x34e67798d38a57f25440da810d09292fb61c4839517d928265428a090b2a490a95ed515077652bc65d52b7a9da302294fcb51070e2e5a5edc38307222f6a921d24317920e34618529ba97a24d41bc4ef387f23bca870c637216a4384150529981f6104c03e5297a40209c2941c68121ee265293fcc3f17de0e4c54e4bf797f216545fb527797b630241c28ab6a4db30bc2778c20a4d72fec5fa84ef17e542de5e2838b18552826542859529ed1f3e85b87ce922729141c38a08807700ec0d2819f1225215e6088b071846215c5e45269832a50a25eec39317b9499e21d8dd694ab17f42fd8a54a4b349645ac8a6707262df2513ca2b096a289a898c5eb2261498e0fb92d324e5497632381e28b8b398c2e25259a4b230241ca8a8ca4b30e3ca2e47cf93e62d645b987cf16ed4926801908aa48753dc54c4679856619e25d7c7270e422eba91fc78d121d1efe0eb87be98e31d84638523b8a764b4291cc2c11ba2219a7c2c1111f092986530924ea46718142c54ba98e42227c5d4522b8d521b72911c179244548a68bf95b0a447142c6075109a01e41ec16a9108a4432e4c25a8b84a4130cf4904521b921e47da90bc5c7085d48465b6936b16ad48261a18b58a1b334e467d4d87822604446c382bc96df065c2cc859516dd417682e90d89bc7457490e93da8fd31fa43958de2a40b1dfc47451fd8f061b7a723c7871c8d47de33f95ae937b374432945c78b8e26f28f4cde32b5d479e0ff92cca3b30cf41a18b56973f2e7c1a94b7591fe2dd28e9cb11096a2c528e5c1bb0c1e397a605c4b5181534e669c8c38a3771f2ca4e517f8b9a17244dc50b58a7650d2312c6d7216912be31284ae936317c44d8517989f62aa28a5d117280944f62cc8597185944e63a19356a26b1e0c4d851338f061cc2207c40f12f12ebe1d68baea26317c472f502f9f8e063c817512d87425352895c5eb0d5a447e1d0890c94e71ddc5394da586e2369416151198692570a88bc5430a7a16aa779cd391de544561a18c30a21705dc74050f78eb21d3c36e50eda8f6475c68e50e98ec21d6c33087988bdb15142f64bbd87262ef2870c0212b3a3a542344e5f8f06397a86dc5970b322b3a86ccc3d0b2a30ea86acab30b2a2ad2869d27b113d43362a495dca187006494f50bfa5261654a9b5003a17e0b9c1679002a17f445416a901ea16f04f45b950b58da2243cad85079855e0dea3dfc1cf03551d9e3c487be8df712d43b3454d89e2153212dc2d304b50c760fa831c80230fec0084403897a100a2f2c55b0bc9132e27d84ca856f1bec15b476f8eee1dba214c6090851310632b8c4092531e1c4944db58cba36d26bac41312f905260a48d74a0d700842a7489f843a227a831c5870add1b1e1c986c6a0af1ddc9ee504f81f638b2008c555002141263bb92f29bfb37f46695045806e508a81ec3c524d940ce1d4955e9d7b1acc75e49018b7e2402813cafb043e2e8a809cacb09722af2808c3491439401617382e9202533860108ce09f3f3e7c7d1cfa307220e4c535500185d20b4c8354ff586860cf45b04fcb981213f45464821863e48248ed4441888220842964fbba94e2a627d8d3f914c60cfc54c4fab885e10c42a1801d04693ea61a1834918513e8e5b0839515293e7e5668c2b071e2e5a7cdc7791861085618d8321042a1ab25a5d2092681266e56b8b4b16be2d848918b5a933326644cd4daf9b5e079a7c2c11303cd0ade15b837a9f0751e49be922c9ecb10f48aa479f9eca1e7c5b0838917891e7e3cf838f16a13d9654a879f15053d265d6901b210e0b548884f13a30e421c1258f3c9e233e4421e90969e0712dc60b4ef9896e2af2779c4b718d93bc6a608196914f50bc5a540ad815a229a777d1dd09553bb68d890a104963d925e7c385179d3b2628581b099c34ad46704939887a24e2739c4f91ce53a1601095470db24a92740c09904d139ee27c84fb153539ce3b992e125950ca63b983290a5934e625e8d3895132a242b74e71810e397a733d5732a9139863c287329cbf55cc63d87210add394e04d84308177197c11a40b7816e02ec0144e4f861e44e2723c6f50add38d61a1936a9c631d6c3994e2daa5a519c870823d214538a600b95ca9c4b389412382412085389676d823b1de5383e7078e112116091c7a04e118492093476d4e0fa29641c41258f269c0b3b0c7f4823d1fb1365e7a083fb1e6d33ae1648ceb047a365a6c9c2c91b26090411d8cd89b270b24673823d1b251e5e83b879722c52bce579821a9c03091c11d8ef89b9b0874119889f8592227a6e5ce9b0afa4c9c1fa4dc7878a44b240ec81d0a71180e30286029b8706042714dbda1123cfc125918a8897406c8c2911122fe3ed48bc908705aa112a6dac37502260b0a0bdc37f02f625441bd49b5936a079a6d7c181125d36a606794309b470bfc96682c29b333cbc8b4824b20f1362e93a8c02895f12bca0a854e80b300f402c4d898d5e162a66fc14919bd29863578a609b0f0eac0f34d73856224b26b2c0210ce61cba396c67f0e59357e8ed83589aa3411476f4d4b87d600a26a3c34906862fe269cc4b5186934ce1d6854f0d5a19649f84d2d832e12fc5bb4d298ad20f3a68cd0db1e8609148c74d13a14609347714639846618e41184d0d987230fc54e84fd18724a5c5f74d0980ca2e02682c6530cb2)) (q (ReplayFast.packedGroup 6 0x320427a8cb295070db454384bf15052c9666e8b25298d24168e391cf00c902d60cb8a730ef214bc446905711a602d45a3419f8e421c9c482412b825647740cf52e7a5ce2f02a11c74310b1505e4fd93691392505c4fc4bed94be35845354a8797da2b4c1c58a8695072a0c1c494daa82f07c429754158a1636329f0c7770c4129ce0cb8ae314d62e4c5bb8a7313f14ebe0d8928b1d01416e82d9086a587447c394938ca567125c1ef50e7a5862d8a81fd0cd216a1594ace94d508b92d3605c80bf0051049610e82c90249042e01f92b31cea042c1bc4625a19a42d4312499b93362d62532cb4d16ae0e145324fcb9cf63f2a5e7c50f03652f060ec81d1035522e62fd8b0e8b27164c30f88b90d950dd6188831306ea0aac0f346258c4a4eba5ded03f21cd05c60b88bcf177a0d741c6817094ab17ec2fe8bc114aa0e4c5914fbba91e3eea873c2e920db3dd411e90e6a07f0ba475dc24b047e3c02453d3e11e3e0b4c84f903f048a41b2449c893211517fe2c385fe9127421c35e908e84a708fc75d40ad914e224c12980ac9df312f477c54119d3608c42c1805b08b9229e12988a71125501e09780269b47036c22e48578bbe12fc42b4027804e368a888cb9713f22e4c8888ae29b5f1dbc3b9877d1981036e06b80da826311a401082a106b60d649cf83af1d2a53a4a958131062a08ac1028daea80b0d441504661861e1982a01cb59151a0e245df4a7d870629f28a0c02107560adc8a082b4a7771d4c9dd54019bae38b248bc0210366473c8e3812d27d608bc48b4e299c5236ba9ffcbef071e2a729fcc4ed0df630529fbd36b17264f0c57153ed8ea6162a972c75125c94b260c78fde84534b241144d8987da36229f3c89f29314f86a8d8f1f20a10ed62fe83b4a7bb4e342555147a0da40fc1228ed6834b157c8a3419f834a067c0f3512b875a17c4895409f813e47729ecc40d00c9437e7a9823d21bd4e7e150829108d14abe47e9230a36b00842f8924f0e61197632e93bea26f2d845a28ae3063a2e4a1bac1e706ea4832869d1db064542de2fe8ad694c31d6c53050a1a1a608d278fc2cf05d23c9412591429ad34abc8714cf5875200842f889290e621d643ad86f1249e219c6b4920d0b16008c67a4f0f9ebe3c7c79f8f0f055a3d5a5e7cbcf17f52f861c18be097cf428485b839107062f9a87fc751273d428694f8b609f8f3f1c87f90a1236a390489b958306be1fb44118398a7af08748ea82c9095a1d4425753c38bfa52029e0c46115554ede2ca9240a76b20045cb53b182f2138a9b4c59520ad46269b49188a7430a849c58468a73f1d643b08a88a00306cc9458e56901f40044075189846630746da889ea0a33bac858824520a1427e77582d31dad425e05580e495cf27cc5be8b7915b62d043b880c915cd41a67ef82eb2161416e84f905b212e0ab48345141873e526289dc82307392406480940495072b341c58a82a2234ef453550a78da2486a800d001215a0b3c8a04e8da222429c1698e8ca14f44ec16790a6a223462488882d7210d4e363ac87610eca2a22497c5c3125d361e6c382bea7170a448ea8e949b5f170c22b8daea4ff42247ec81911f11343693f8d0c86e702741b98268a6733a7c1268f94a49b290c0558acaa0f3300c99c8ab092231bfc83c45cb8b9649320d0c1a70342244249fc233113e1bdc10e82c9046608c460e889f003a007c49f5381848e093485444e98df213a2962c50928f5238e36086c31fa10996471826525894de6927872e8a3f004c0f3851f01ae00a2490c09512414b1647192c4a6ef043443340df803e037c7c24e018d4a38028e6d1cd22e61c548b55313911209449894ce18d4a33829bac78900421d9c4334cd7811a335a489c91314314dbea6594eb13994cd634592a51e064cd29b1d36306820cec6145363832e0d1c5b04f038eb2162a4bac127033a004c01445e98c6217a44ba48d591aa12f47815357980e12fc6014985a53a26141bd42b5a53a0dec15a837f0052075c0ec8064a6a30a5c74d5349a8a24aca153c6770d0e153a13ac275054d4d0648180c0a66b008492792a48feb156c3fa821aa6633cd41768ec0a0230d0c80853298ba20302132c2650a9d049609287368ba3024c13385d0a64f3be45515305825e0c6417c5243a97612fc83bd4f7248537e66fc907686cf084c1b34ce18eb21a8c670530387d601927d7cea51f5e092c7c350c991fa153a4a2c94521914bee2b192ac8d5b1ab419042918c220a42700c6a707e91e5e3cb8d139a26092470050919dc60ffc848429181ba0a42962d3630a9d412ea508c388d3f01b45154241a58a1a7a11dc2411dca08ec77d4241848e090482552f78b9217343d64f0999a63c22979c9950eb244a21b8cf85058506161b88184a0cb01b40f99064a5e332fc25c8ca6a5d3123c1804671a2de3ccc125907c8cd7510424a45338ce214cc3354fb381ca4d24a4e49bf937e3eca970c4ef27d2143444481c110ee4b8a700c2471ecd2cfe19e834306662cfa4a2ce0112893c268ea8f092731161e90f91d5094e12a42c38f08a1973cbc11e90caa5bf1aa40c452d38f1223fa968ce6b04623a6c119814d28294b0e2fe950ca5833cbc3888f32a28f15f42d54945928a3b8a6fccdf9210e0b7c8534981930241c283bd077228e0ba48b3520d9f0a0b0267ed20d19f9) (q (ReplayFast.packedGroup 6 0x12bc485857b05ca3f622bdc2df05ba3f8a257c981094b401483f82eb1fad12862b3803d04de2f0403f840da87e53544bc43218bfa414a03fc03d00fe035c05a407f864200f403f85f104da09bc2068043091e12249dd92e5239e049c255892b06da4aa49568796881b01fc137826d06420464010803d1ffa4aec9dc83af059a4d748a88e571af215146fc921f020a375c786850f2aee4eec8e791b5125211a49cf89790eda08ac71481e923764fe445043eba6d64fe21bfc75127190c8605a803c848307ec4f740b584de2f3a03fc03d1ffa0a8201ec07f04da00f42b380b5219a17cca6a824101ae0efc0bd8c9f0b8a0a4c2e9832506ae3af401742418ace02d4a6a95bb2b8a42d401e82930213104c4bc92d52a4d02d62b3807f04de09b401e82930752174c01087870bd612841e081e9039a073c9468109016a010c1168e75059a0c82084c021021208b41208321832e0d2401742419bf2104c95d893e845b4b4425741098b524ab42f6857b19860c8495d82bd0b8a00ba05ac58d0b524ab49b0857b26ee0c8416692bb032e02d495184cc80ff01fc25090cd007a0d2c85a83bf0ace17cca6a80d706fe0bfa03fc07f05f60c0408685670086042203fc03d0782073c0e681e90be217ac3c382fb0602043414985d30042123c24493dd04824b9403f8321043a4ab49548797164a375c7868105114e03242fe87770efa1294926844701ab2b2c27a8cb080af103422e403d8262035402b8469059a00f43c690b50602008413682a105220ebc308822d18a22542116c2cd0f1a42d42b3899e80af00f409880d50602065cae28131135e09b413780ad26de3e7c92c818d0a2229a433580ab1f6208b201ec2a104da0fac234829100ae00f403a43eb8be209bc136813101aa0c0495d85eb07d60b346fc846905224ab449f9533036a161a1f5c3eb0f2e4ab44a243eb8602065c95d8021099a0fac2088e0f2a4e36644df942f043a06545f643eb875e1ca439292af15120a2ca9342b389f63c6a06ac2a101aa0ebc02182050eaa0374234422d8bbe298a06ac13100420bec08683eb0566159c02182a10c1e035411690b50f1a17cc136899f0c1508b62f894990c1e08b4136892a87d70a8446d813105f6043401083af0ace123c021848912ee42d486685f3247e09b42e083ea92ef010c2b382fb021a4eec136826f12564ab495485870f2e24fe6eb8f0d020a3ebc055893f0b2a2afc25a924c927f01b47984929a21a4522132d0cd0f1a53541328e56922f13ec2768ac492170b8416d82e320450fae16186b5253a26141f58960914f2c947868de10209214e0218e7490a33f347c9824b1d611ffe8b691610d7a45a2335ca29137d12be2578a6123c22a22252c85310a21ef445f80e727c24932250c1310ffe19ac2f580d70ace174c19288a7122e09bc1de802f0b8a0d541878f0d164a17f46eb81050f0e174c6ba841119ea13ac485871a805f065c1b68a730ef2505c2dc888d26d221b40178b85094a1284036934c922f37f4669897710390d561aa8e7726663f72453c29302611ffe1ab866b81ae1ffc0988929069619ac17f47ff890604c43c3829306960ef449f872507524abc136826f0796035c17f84eb0bd600842b385d3114e1ffc08890c327ba38b45928f0d020a375c38d85fd121702ac8299012914f1c946ba91408fff0d2c1d485d312121d843ff8d750bea38b478681051bae1c6c0559053157a12e492647ffa3c2129a06bc1310ace123c02180d7025e049c084820107524eec3c38929236a09bc1ab8867122d17fea488a86821356eca6a8da281af04c41df826d0912159c02183a901ae56eca6a85f3216a4334ae2890f0bfe4c9c099835702f6430c90f81088a47229ca8d41099c5a2a0ca8d40d782620a4c1df83bd04da09bc247848900860ea42e983250e0a17ac97293bb1c8e46d41f480d702661d541ab8e750046042406193eb086a087497d85230ffe203c746908324ce3ee23ffca7306da25548c245238266430c73a890b101e3a345928f0d1e3e1ffc84f87770a464a82485ca7306da25547e340d78912123c9728131077e46d41f4873107524eec72385eb077a010c1a581291b4610d4aa8801d01ae026c48543e987d2129a4e5d4f3139628341c289d6863b2d045ac8adb063a2de27ddcfbb032d420e887917d05ae420a8ddc77f07760bf441681c3237504c6098846aa86b159c8b28bce826304c4a19d5bb080e50c62348e950541327e8e582bc86ff56ec13685c1080e25e40ec81df03ca0dfc4879441193d05ee2e083ab23fe472c0bd5327808604a46d151cb875a0c4c487413182620a824aaca691b9d0d5680d8955210d04c61d785eb04da09bc010856708d21044203939f0c22472c1aa813094d313b427d8a6886ab159c247890d062e50c41aa4b5f971a2d7c5a1831d15c13be674f8e9d05da3ada060c99101812a7e77c9327096a2a7a03cc05700f125e64bc846aa823475474a9410a47f48fc2f95431843a0b243928729121a227c6828a890d6950be2038cd29b4700842038da308d106064b384e3045e0602146c28d046146668cc8f6a92f3101c4bc5409875a5022a15d4690a8a51ca963d4a508b936c66d881911a9947760c084e8a0af12f49634cdd819251f2659c02128a256525a3c10b01591bee4fc86fb13e925d60d18974950f) (ReplayFast.packedGroup 6 0x1a8412582451cfe41421cfc39f07e924e649c91a089bf1474871445594ca2df41c78a7c8557115404d84df05550dde39589648133026415585cd06ed2fb69ff8b6897b71ccc2e686f71d012a9686d8aa70b2a2a922a3d1ad1f8a10fc8d745418a8e15042d54baf8422018c0144bad9d9e092c7f04b91813610ca06bc0d71b31137e26f8434971729c476d4b7da97e2a2a15bd1ff056d29ee3ab938494e3427c16782e91e4918d653d863514e129ee5be8a7b16ed2e26ab993f2970b138428e484ba006212c9244b65820219b226cc4d91ca52d4ea36899295cf02b4a8d4ad199ca343c7628cd8959b1b0ca2b4ac98bbe266a333c5550ccd2a0e54190af0ab242c2541c5570aaa154c8594a7194e213ec5cb495596c6177c5c9490192aa24046e74185813206122d4c5a926d62a0a15bc2b70a9d2a0e89e8bf68b532b2454185a8959316642ca8c54958f00849a9928d270642d42a74ac5a12210041fd8edc8ccf1af43334a879b2e10041fe91769507165c62b44f589ea32ba53cd0ab206e0b5489f4901920213d45c54917922e54f2383c6170e0d29ce0fa81f31431045e0ef811701b529a61898050807700ec96b4a638a1606ca530cbdb256d28fe3b9852e9463285c50c84ef143d28a63f48c2a89bb31e49e9443189ba10c2506d0e30e3610fc87249f58e5e3c0c9bc49d7825e4cda23ec02308fa3bba227ccd3089d237e2778cb48fa3237c27c87d0938f411c77049b58ee6478a4d8cb89096a2e5a04fc42f013d12ce2598196847308e49da4673a74e19cc643498589fa13ec5184935813e4e62494c9d1139e13e44eb490192aa29aa472c75127d920065c08b648fd3307c2798c028fa3237c2768c24847308e440084ed17211e665e58b09182630948918c08848309045b0451d899614745588acd09e62b02363c37928ca24d235ac2330b0649ec83142ad855a3ed2356c2691d0202544da45f38be628ec3568a2a8be717cc47246ad89e62912339d3a715a613ec65f44b393f212cc4fa463589f213fc535462983f61102140d185222646048ba918b0502435a312c127063517ce27c84ed147d17a6761901f04963f620bdc06d139500be017826f04da00842f483a9053a0efc2b3817b0be60f2c2438625069619ec34595af216a50fc48786b5080e2612312c5e9005e0a740bd83bf0be60ea401086250cee008431285eb0ace11a43cc8baf06ad17ce1d490a682f700bc2f4829d0ace0efc010803d02f617ac2088c7a82f700bc2f4829d007a0d3c1a88567077e0ef414983a904de09b4866890129aa17cc87b817b193e18d42e283cb216a08cc2b3943f29aa174c6ba8da3279a225ca4386288c6b42d42b3943f004212242478967091e0f2c85a82330ace50fca6a85d31aea368c09385230c532b9c8888a6921c517a631b85e9005e1f44a1945e9805e18dc098459f8dda1b1a171c50b29d108b67f5823d1d8d04263bb877115a500be116802f05c60a4c14e803d0aca1a2c85a943f29aa571408442e38c6e08b401e802f0d1619ec171440d8bd61f12116c02f03a3104421b40d7a7023db41248ee480ff55cc372859f0a9500be03f856504de09b42e9802103a217a43f491e9081a17ac390872707823ff41d48293255e07a40e78493045a25dc33b86ad2576035c017910322122eb40828b251e1a16548209539268a19ac53c45e98c6a17bc3148631206631aa206c1d100fe47a4136802112ee4e7a0e8c07f0aca00842f4892907521e2c92581d1081a17ac39086732ae623f4568440d8aca1032494c07f0cfe01fc86682e3880e438203fc63700fd0b7e49482e305be0b6c856407f80fe267e20886e2855b3e947d08fc3055a3efa4c2c09f095126065618ac892ef19dc390872727cd25962f58729136114860ed852092a34d74172493f924a32ca2ffc02125cd132e26585fe925f02646d246af853e44b2184c17906110a3602d828c87d31abc1f445cf8c1a36221b9c5cf06e5229e05e91e68faf1e0c73847cf8ac225923e4c1ed0fad10761e1841c8a430734290469d81261a723b7c7831ac91cde19289c68df70b9471c82cc813f075c0ef809e8cd70af40ca81931ef51336041942d21e20962250cb810361103e00b8d5687d704b40938028857b401c8a481911f4d09960868e390cba0aea06bc2bf057a044c946403d84de099406b803d00fe04c4100834b004e2f3c8664321a38e473c68481b084cb099403f812f00790996180807f807a01fc132856729aa56ec06b826f178225e218dc21d05921cda132c4a100fe433485a803d04da09bc13283a9089a080414987510e9e1d4cae293bf1cae4fc41199527063600ec6c6431b891e471c0d8892f081d099603f83212b8a0ebc137826d0cd6065c95d84a1219a00f43b782651cae0c6cadd93a08637065c3e487cf099a0fac28591cf06364aa43cb43eb8f92046437d91cf06364aa46cc8e0f07d62f9a37dc03b0f2d099613690b500420992190c66b032e4aec250811900fe433401e85d300421dbc4538e570df61f2418e9137064213e434d8b668643177c5a98ad7064227ba37dc4cd0df612bc0fa81fb16c1229e13690b504cb44bc0bb856704c919ae01e807f219a12841668e57216a008413693bf0ace2b1a2d4ccbb26d630b2171d08905c646322bdcb7d16b20e1c5a744afa7ee2b5c8738b6085cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33d425847c5aae644a2258ca8d01c21f1449d9277093612c497947c5927649dc24d8cf52a96269c27583250bbe41e23cdce53250512c654680e1093624ec93b8cf50f3641e42358e5309611e6e546893b24ee3a143add2930d931a6c55846938d02008497991290dc617bc2f586a50f8912c634d92928937500c24d8a7f0706299a24dc385071e2d3a201c3d309364a4a1e9ca8d177e0e245ac893b24ee0084340907907a6265495291332a6e174c27585f10bd655cc85d858d08064bbc5084403a256447c1d7902705910f4e49d92770dea300428b875b151a2efc0b683a303e223dc3498bef0d922ffc258813d0a52222443b87a12656030c20c879b2a6e100c1e883d308ba2ff24bfc3251c991e6e49d92770dea23dc3498bef0d922ffc2588a8d03e200845df838916b214a444687cb053e551c5088bab220e12da364c93b24ee1a4c5f787590f062a345df838916b21a04010956d2a8e4fcc25e9537064a0d34039877d24ca2e82349c93b24ee1806010946c89371a4c83c8779053e284449d92770bde2a340f8829715f603243008bfd08be2fbc25d807109351806064877903e2180436480a1032a09c4989852c8d93032407387b9111e3a2234ac25104e11a4ea9b90790d6e25fc5df8983127649dc85f86c90cc64d5caa08e8926d2223444485d30ab2234c43b87350d9613ac34a86930f3616d4995850918011b2635b90bf20f21adcaa086c8927724eca5b8a8c92770e4c69e48cfa50234d45ba4807a1fe129a044d05925323c2c46788072172092c04448cfa1de03ec49d8f0a8113022487d480781f608f47854089853e15fc92390fd052a4a44181830f21d603ec7859059119e1f9c40380890cd23fca14cd20712e60c3c9488db505160a6444c83589277057487c48cf8aba00c410d82e921e510262be84090b55069631881a48ddf1bbc862906f047a08fc792941b22851bbe704914320de092c94c8f248d731aa48fe469d8eba014c00a85210346233a1cdc7f910460e6a269cb55105512be0819214888712ac19ac0210b021efa0f4c783175244d205ac335004207a42e985f10bd6391c01781ff017a0a6c18480b5091e124c24492e5239e4a2ca748e67095635d41ad8295257624ec6fc84ae816b02d40f4d54f179e15a4907840713fa553c2b48bcf090e35e473b848d1e2e4dfc255920f0cfe1a2c53d80bd0cc60cd420981e9083248f434e88b30eda1e1c050893b137607dc29788891116223c44a8877109e1ee441986b92242070422192bb2469110e22184d32576381a269cbc91846301c37784ed09a5110e5ff8c1509da110a35cd4cd26d627bc50a86b9143926ee539936313762f7c5218a351c6228625efc06d01c926ee3db87b911a620bc95e8c2927a2305a49dcdd706da0d6c70780d7054e22841c18bdf09722f92153c4ed097e4e520f4cbcf2a9e15a4907841313fa39dc2468991090e3c5c9bf84ab0cfe1a2c33b8a7b1aae02f405083350042117449d8979053a22cc153858b25760d6c10e89bb241a07a43cb8105164a032407387b3065a495c4508e1b181526ee1ad92bb0f2e375c1b680d7137610e4804910505aa41d273fc2e706d927f65e7826b13f92f3e5e78e778926553a49dce9512751b2674484bf0d91352e073912114e511f6366847d1a9539c60fa83ba864f09ac1934e578ea244926d2c0211b49394e010956713290cd696c8563066a2f3a723cd5b2869036e09380da9bcb17bcaa74c798ac6144a0bac1b102ea31e2190c0210641361e7918f150e263c92590c5a121ed0b5e86e904305ae42f24bdc5fb0bfa2c82479c35b0c4f48ac1a940d581aa54f22f3c7570ebe1cc21bac3751b0d15863c285610e42179c313897b219106d60da93f5274921ee1e3887a913b075c10083a9113a06ac0788038913b075c10083a9053623ca10cc4bd0431106e20d9300838b1dcc44e81c51bc938e644781c325fd07160e181bf038a054a25bc13d096e4eb2718c1f509721a5c1a3945a9c5304f425b95349bff0d3c7354dfd8efa4bd48244dcf825e0d5a067c5fd2482033c9284dab87520eb446d4da5aace264a6cccccf26c1365e19e93d49b1307dc0fa8c029acb0cbc19d8b409aaf1d4c7184d0f8b461752684d1df01c91f162af87c52ae9277650b8a1f140a284ca7189dc99eb00bc672c63708d5045e0ec811699b3092c39d4cb5862e08ca4d2c0432af11cee122873a8cbf197c4d24cb3a3aa30740eb939894fb29f41fd84011ea1260656289811dcd2d7e3888533115e480a553d501154d06160c281ff053e02f414a81b3114e37fc3df829b06b20bfc1898271294a0264287878c830b0a7c17f829501ee09c407780fd05363e141ac928906220c4ca5281e7030a02643c685090e69118e14f920b08c529f68ce83fd1ee90c7614f8a7d063a44dc2768b5e993f11e428e44af853e12bc0fb81f516c131e601083ea98e331c41914c6b98d63dfc8174c6ba0363ed40c8918498a3158c1e74bf78906129a5becee702b23f7a53ec29f14fa2552561c30f1b0d1a868db86a11f9129f614f91370bbe2b5c0fb911a94cb318c13f8b1493030ff484949178d4e127a06ac91701a913d64c08ac309e927d614f8daa92cb3a8c0248f22921b24e44fa45418b5e445c2a0855f2a32452cab9890c92731d4c3ad872e8d4324e485141b98372) (ReplayFast.packedGroup 6 0x1aac24691b9078a120c8d543c58d3a0d8c3ce841f0c8a040c176803704120f1445e8dc70fce15ac42f878f08ea011424b83d7232e101c1fa46ab86c610e48d8836308721a7421e8fcd0ab61fd424991bf075a3db4355927105d21c4c3f688b52a3a12248d647f586c610e481a843d1f9a05647b6841301e601f234ec69d06c610e4854469d86c610f47ca869d1dce36dc3f9c0f30826014a34ec48f0d3a3f7a3ebcb7d21451f1607b89248d3b0564851436386c63f0421f91a5091e40ac1b18fc1087e469484d855b0d3a12348d091a90f53050c45e44c18c5a11aa1b1c3632056426c244919f091e469424991a909823d641d6c0f308264e8c53a812f07591306018917b244e2cf4ad24363a1361ea41b191a5030e13048d48569234215b40ac8f58898300dc38882ed117a1f9c3f787ed106e1f0c45a812311e214cc8d0800d02b214d426084b91eb20f7c079936723250d8e0c3848d090646a48cf917b0e260d8c84d47a98f523d6407987af90d653723d4c15923411e76acb92188d3b120c8cf41438fda22d43f782ed0c8a050c3d74199833226ca0bfc02102fd0c76395831c875b0eb434e475b83ea4c8232fc7650cbd1486108897683b30764290405b80b65762218c1f714e5026e04d84308227044c49747579ad2546a15ac0210569060610881808dfb00fc4ba466b84224f5a30ece91207d128601084a082cb0cf40b245efa36a1cd22bdca610af50ee601a87f4857b38e49e241e98cd60af47d6818f201904c6098841103d204c401780b5053603ec2f885eb04da0084733835b06b254ec13c942f1bae3c4a0f4c13103d200bc14a80fb1266549c3cb92d11bad07a62088131826218740f441318bde17c41e7916512fa1874098801500322da41dc858d20ba546c33f942b0b890ee637e8bef064a17bc61d877f016a2a740988b69284a20bc45d85d30c3d07a637e8bef016a2a740f785ef1876174c986875704da1bf45f785ef18761dfc05a8a9d03de0ee441788bb132e17c42f585d31bba187c585858d052207a482e461d8dfa02d45f681318dfa2fbc2f78c3b0efe17c42e983cf22ca02d43458019153a0c040f78131264220bc45d8295161617f430e858d20ba10541a693de8eaf17ec61946fd853a0a6c235468983ea0e3ca8986888d0703a490e879c8b471a0c2d186e28d931b243bc877b17e91b2662b878117f11a060fd93471a9515ce34084110ae5100e6f89213080515ce7f186810ac6506c76885730a2608f47f74397898e10e41cb469381e64d9a340c6811da2104c07d86811da23f8c81d823f00f23fba340c6812075198621e8f828ae719842b98ed10d03092c7f14573882615ca330c63b20751966162835a83cb07943b4845c80ef01dc27f84f9154501de8bc8c5880ab0fb4ada405380ee29d402980551315017e10e82c9124a016c02f898a8c2743a422e45619bae0a9c42b43ad81ee512431d8493075215841d6940905dd0eb63ab87650dba0eb41d4835905f515860cc82ee80eb249403a44b1a39a453c8a487112299067e2b28561033d126e06e82a086f31f44514436783f20ecc41887bb01ce032c1b3837918c613cc64743798f5213bc630436798d232442768c9684cb05dc1328378850f18ec97b836708b20a1c309431d89360c74258821d05921c94394889f00420a7c95786d30536526488f835309061982258c7290936157c18e8021053e17ac03f92ac893700843928729063a227ca4c85f10bd6105414f8461052a227c6e68dd11a650c7639485f1004217ac24d807f05361424392829525d2174c14f92bb09624abc2f683ad0df60c72258c0fb2a4d126e20884158be217ac14d80210e5223cc63d912b06b1093e58b8c651762087c12787f31c350dd632c8374880700d470943d39a6a397a1d7c083006604040c78b83279505fe0bf928c87430d0c1a48bc8870b09cc11a43478eb21d4444f8cb484f30d1c1d0849b127649dc010827917420d64340878307a60e142018bcd16a6221c2f885eb005e55cc4b583af0592087c57a4403868e09e41ac83d320f21e041d08385174204ec192897f269e54dc14f8a0684f3126c1a3834d2526100c258907907420e1420a8347064a12fc3498a07053e54dc13c846117a11a4e036935f03263902258c3a108060e141a38325179a1bf483c4347893624ec93b868b068d10563bd8402868f12c494983a10936550420183850ef60d1c2608073082a4d7a1a3c693127649dc39a84eb09624a4c3648a07177e0d1c3bd83a103d601b41dd883111221eec3ad9537052e20d457a475ba5ba2f52364c29f052a12c485f953725262efc1a3877b074207ac57a83bb105a20a440988d324ae23d4ab78ba11cd62f4a349c4b125262efc1a38bcd074207ac49d92770ba617bca9b854b15ea17f485f94b28a970a5401744b18742126c49d927700420f4c1c284b1179a152c2f885eb0f89152e3408da5134d12c61d083d3070a2f541e98781074207ac10c889510664c821d0c4b1139e1d6c556813d127649dc3648ab520f212d424d8681053e54dc1d080870a962a744bf86928a97021c3c1802116a651b444385f10bd61f5c44c854a8eb724ec93b84b1139e1b2455a90790f06126c340829f2a6e2a34353956d22521634192834d14ee04ec726946b27822a72364c6c9151912c6546875b01c2)) (q (ReplayFast.packedGroup 6 0x55042ee834922292dae1a18bfa96d309ac88581aa96bf07e4aa94977939a25dc4f74b5580de07cc446888f0f961ee40b381c311e12d4e3c1946d0add2d3e3a286ca93fb15bc37a89fc8fb71dc43ed4b3d8042067a57ac6f326f5162e9bf858b0d752a9e5538e9e95a33e442008f94954f06447724a89824216aa3f9cf952592422a026c04d0fe5215e02688568d77013435d4371809a0dc2143c04d050d0f4e02683d2833f01340cf4921809a2482403c04d100d233e02688ce873f01341cf4375809a0dd2540c04d19651506026854094ff0134914403b809a00ea05dc04d01751036026840c8d6b013435a46ad809a1ab253dc04d268104ae026812a8dfb013437e4a75809a4b0a539c04d2261299e0269374834301340d0498b809a262a28fc04d0a3d293e026920c9487013495f4a35809a3e12514c04d22fd171e02685c6940f013490d49fd809a485a4dec04d137926ee0268a889373013468249b3809a2daa4d3c04d1371265e0268c1c92e701344b94013809a004a01cc04d0071243e026890e921301344844867809a219a481c04d1205194e02686529037013440d48fd809a23f2459c04d1165226602688988f5b01343d64755809a1d52384c04d0e1115be026856e83cf01340f34995805e09c24c1c0fb25ad25f69d98479299d037e02692390046037a47dc04d124209a2478c1f326391f3e0fb81eb15611e466b295c88ed31a9c9d94765a0ae412a1e2c3c5188d1d7ea458ad68e67347496345e99702293a2d5c5e9203e16ac03385e9203e1044702863b18f117a62c685e90b1a105c81084130ada14f42b485730ebe405480d83fb0d7a1ccc24190190022126461e95b518691cce80d85730532105c810901d0e6a1c44399843f08723df480b8217247a3c5c3c884648ebf0a649b345aba8363b0a204c56308110a662d5901f01f63b0c7ec8299052a3df414f823d1fd2091c2bf92fb2522401c35b830f248e3fdc2e2925d0ae50a6602685ab203e03ec7618031053e406c11e8fe90afe4bec0ae86b7200e0a649238ff71d8a15ca2d5cfd901f616aa20bc417203e3f646ba85ab84963b0a20bc41128363b0c80d815d200e0eae026863102aa23ea16ec6852a1d0b1e16d82c705ba3f521d4c04d00824d02177c41727b10b26208857883c309c407b82a083b7331c5d741d384020d4a026c04d05de01346e24087954e12f4a31404d92fa0b2410e81e103a6076c3b283a925b2503c4c18995134e26cc3e78087095606c454f83ab0086265c02643ab83a6260ca06829f12fa26cc4d381db25b206c42b185ab075216bc3af84e5281e0eac3b495790e5a33ac47881709367503c6c949a79306021c24381db25b250342448c0f2886265414f940f0ac625f416481e10b5e16ac8e186b719862b4454f8997847a36c24cad2d90ac625f44ca91651a292656043940f25b205646654983a5b2503c2b1897d059207843b2848f091a120c1e7808709560054a058995199634546a48d2f1a4a260c4d3499592fa158ca0783cf002a1d940f084830956502c043848d091e0b240268995132e35346df8d9b1b22269e322857507fa25d24cbd40f12fa12342418563079e013411e82c8932b05646b7404d809a33da4c1c10102063484a218d2e92ff19140818975893225d24bec41108260b244be941f1b56387c1228ce692fb10446e24977871228124bacdeb284125ae7b791bd080246ca4a0c3c70206380a32ac0730ca903e621e80f8927710f49164185a88e061207cc5b5010a03e49be8d6c925f2ae41c38a8091ef3cf47b587131ed122be457853291eb15645af48f1a4f652ec44c84bd010d21ae6d7852c83971c4c2ac81ca90af0c5460e47f58cfe2d4a34cc0210a2251b433f831d132518ae744888d11a612fc3bc8d610d3257549e745e7a4ae204447a41e58eee25020d2c34d261d05562d780210bd6157c5c485eb0fea07946288019002e157c8b281a50b5e1b4c3c1862b0b5605542a0856f092a1bd424095cb1986077c22e847e83cb314400b80150eca07842f384830a1212acae5940b03ca11fa3fad1f70b5d1ea68b283008e6730fc61e92a7093d1aee2a7924f121e1cca355c8b511dd1a761878c408c830d8c21f86410d3a12348cd469d814e014a320c36300a610fc355869d0c82029c247919a8d3b1a7421f8053014e466c24191948d57029c8ce469d9bda014c05391768c83029c812436386c63e521e2c55b1aa50d8e02983631f02124c7e883c505d23eda1e2c0a71f7a3f241e284931fa2156c24784891f9a3f1438886452a3a230c465885f0fe211d41ebc00504350f1624c84891f890d8e029855b06c63f4417688bd0fce1fb43f58837116a22b41e28fc509063f347e4871111e214cc29b85350c86190435d85e1014e3ef469f8d4123f217ec1eb92991d650f5e02583fd07b90f162ad81431f910d8e2b4856d1f920564759405386c610f402986ab0d3a156c1e2848f1f010f167e483c5091a3f421e2c8bd0286120c7e2407581e601d2029c6ab078a014c246848f0ae612341eb81591ee90f5e2468e970fe5014e1e286ab0d3a0f5c3d484130906107c0798e6d00a51ea6355848307ae0f1434e841f02b23d8220fc55b0f510f5e34e86ab091e35fc241902d0fe63b341eb9271203d0f5e32287ed116a23bc80f43c58d560f142479030878b) (q (ReplayFast.packedGroup 6 0x132079c4850816341a02cc04d00b2124c68b40798ca2041c46b4059809a34dc2b4856d02b23332026c059009a03cc68b83ab1a8a01e40e38d31090634dc69d80f91a56029c693874702b23504a0d8ccc838f016402680f31a2e01e4acc8d1a81e701641d5804d1a8a01e42448d310c8a123cacd8d371a76217c38888c30cce19a46a0404d875a0eac03c85170a2a01342418415038e35dc7418e7901f21c447288ba119fe03cc49f83db1b59071e0268483082a108403c83cd10de47d41d5824b0856029c6d08dbb038e36ca215c07904961d1c6ce442180f2013424184150e8e1af41d6842b0842359a215c04d09060eac03c80a70d26340c67980f91a1510861d580790a2e14546778e3f1c8a03cc38880f91b3a38cc176893f0a66061c2a788c8882b0eb496c83ab00f2145c28a8e931b0239f4745871101f239640ac8d0701e624fc6dc83db830e16cc45e404d875a4b640268ac117420eb403c83cd10de217cacd85cf1ae101361d6849507b6013467c43db80f2566c42f88c3009a01e41d683ab1a1633546fa8cec875b0eb496c83ab00f20f6c20a84211d2636e4acd88690fe249c47174421a5b20eb41ed841500f2191428b8519084210ac26b8e3a885711b4200888288430eac03c80a7091e566c4308871079a394473c80f91d050f3628c85150799105603c86450756341c67f8d0b0d7a566c42f88c3091e310c681440b8a361464ac043db875a4b642448cf91cde092c6d341c78872108207cc439081501660e3805900f2120c24480f91a9e35ec5d788850fe2560c2d540f980f2016407c81c70906122420a846d0856259c45e87e7106e39e40538e3f0a3614643a38e8b2836340c02583fd07b510ae02c843f0a0110566d08e551ad62ebc20a88bc879b1af420084c2838f03e402c8079038e392cacd886910c61fc443f8baf1caa123c6b588bd1b41071e02c887300f2146428a80a70bc6071c23f842b079a31b421f84a71c7e01e424a8e790cd22122253c5190a2a142c2848558879b11fc21495b512ba12a4253866503ae1d64272848f1aee266440383cd12c1257671b86791bbe08444ae8e6f0ac60dfa4aec7471cc921263a38e8a838f145c28c8515193a029c0e34665ab3621a43f8851b0a2e22f40818dad1b3a15443a38cdb283636e22f1c83f10761fc48f888812b362ebc4b38e69117a123c6b841c78a2e145462795b5038e32c22accca7157a177405595a281f301e407c80588a03145c28c85152b4e31b207cc51b084a21248f8959b23ea22ac43a884d0fe21ec421e85b50ab21d240de81c90e7e146428a80f9091e257445e80af25b647b42f18d770cca2e1c26140f9887a146c2128849110214048f8959b1cd212246bd80f91c5519e628d851921290216042851b0a2e19e202cc3ab00b23a0a33cc43b2b0a19e202cc3ab00f201647228b751a161d1ca0d8e928e8f146428a83fb0e8d01661d58b7500b2342a5bac87307562ea42b18b751d252ea61d5815922ca3612439c873075610442098e931a162dd61258dba90e70fe403c85190a2a101c20884131752220c5df86bd098621bc439883710fe12145d78b74977f341c2448ac0975f10fc28048838a3614645d7883b177e220c7214bbf8a32145435e84850986564471b4baf8a3214548f888752b36130c35e8e6e975339f467f8ba1849636b25bac4831c7d2b0673e81591b01259e6d9895d8906369a441c3db0096341a3a3c6bd12ba121233cc5170a2a10ecac445038a2e14546798d030876140a2e7c1591cc90dfe1bf93c887570eac67a45bf9ae239940ac8cf8828715740a145b38fde153e4418504882b1fc444243ab8ba60a6c2d98ba1053609b414f8567079e459407e80ef002a0eac24185410a9e1054a7f90b5219a53542c985bf06a6487c23f83f5241516fe48388a7031a14422c9c29f06b60d6417f878d2395153e14f830105ca1b8c5b792bb1c410eae03c826f0ace45945d08295053609b4070851525620eac1808ff516e90eae1928567079e00548b28021053e174c23f83ab0a8616fc90583f50a9e11e44b3454f8e92145c28a8caf158250e460f43ab8756159c14f85d30a2e146428a94ff2776482c74d854f0f0644ccab686f51939153e1928021053e1d1c28c851506b60d6433c854f0b9e328c6248ca5250a164a5d0c07904de008414d826d053e03842e985150b86159cadd85b3014e0f3c8b28155002e572c37a850922661cc47d48b7506b6261c1ac88e50cf2153a5bacdf71b2a348c7068e1d0106157417492688b670a7c3a4851b037a14542308c932b82303203ccdc116ea3a64208856300f208f42d98df2970718ec2044b75849601e668880fb1a22506c74c841300f208fc6f9490785fe0c041a6837091f7118401740bb967e37a495d407d882601f407d80ba85bb2cfc47d88da817702ec14d8b3f11b60c9416e40bb853602ea47dc325086d02ee5c192bb0d520a5405a8b75017a07fc19280ef120e2e840ff829f01764fc40eb81772b9a23ec52790cd04e12e8605e80b5052a07fc14f8543216a09c49d7848f16d12e0e05e832516ea2e0c5d4930517412ea60ff80bd278d2e860eb8177063e360c5c4c48d03652e0e097952a8113020c042808896eb0c9405e8b83016a2dd498786690f7d2dd614f83252b8a2dd477f4b83864a549a5bac29f2232) (ReplayFast.packedGroup 6 0xfdc53b832f259e20c44488219153a1f3c3be8ab5124e12d455686a70b464fcc296847189d614744be847907d21be2228c42108e22a32210c3f714ee10cc559829b139e0a4c21043f788a211cc1ebc3f715621f3c2198ab30efa4f949ad83d688e72a3422884719c6a2ac2228cab10f9e10cc5598ab5096a12f45568a9d19a6487c9c4953317d60f442368aaf15562adc28e86eb0bf64fa422885d9111110ce14e8433153a11c4546829f139e2ac414b8a5300e24e72219c43308be2aaa238c433155611c422f8a9c88e312f45584433853e273c0658ab1151a1e0417e442b939e2acc3bf88e91555109655a83490c2a43543a286cb097e2ac2210d1c514a50fde14d89ce87af0a4c529403d807a11aa15cc57112e90686174855d0c8a569426388c31196217c3f883d708ed044614f857881f334242dc40138f12044431d829d0342189c0d0829d04d618b431d82970222004c3c4829f004219fc32986d1134e4fec22f85cb07ee02e405f86cd07ee0c9405084870926123420993b106a60ae46de80f9061e546a15cc35313223c5c192802101420ae400f806528d244bc5f3857b0816177c3cc89b513b9102e2bd840b17cd0ae605f8b4d170224b418782b917ce15ec871840b84721f4427684f917c10fde010892528a21ebc0208487091a370c28e8dbd015a438ca3486c68343068422f863b0dc6062435292810c5a09bc14f80210082121c24683c92b620fdc99485d1056b496c48c41a18c764fec37141118c761a1408886e282531c4c457957e8223102c094863b0f121a14137829706a24a641a6832500264a0c36e90f704d60d1c17f811100820ad2088d28f09d61e24ab68297053e0284484801f28a204444c581a10186117c716951b11aa177c4898d4b16be1edc3ba87cb08ca12dc653440b82521a1431d834d08160bfc87b849504d64efca20440b8f120a7c49294510d0a55b401086dd21ee12543518041042e139c24041298c761e24342956d06a20d3414f803f025e04a44928151040a29ea1fbc18904d633821f5c6df131e04ce3548dcc80c31dec5af4013853e102c01f806108be004c492945107ee3314ab582f70265004e20581a3033a004c01080b907d5018631d8789053e102c03080210dba062417b934903460674009847f08b61c245a6406180421a941cf80611249102e3c4829f0c7618b420393fb04d61b8c36e90f724560e7c00f8925053a102c9df890905fd105e69c8e2c881719343c4829f09820d4c205922a873f1d64353839e87fb26dc7de83fd1d65105614e835288170a5c35480210ece167475e8dcb07ea007c53343ffa5a2549a1fdcf112149056e0ad8bc687df1fb429b8e14837f24a44c294ef1489054e0fd877900da12fc1a4871f278a2e3c3a581c3037e054a1f0c017003a008c490817f19a10f6e33f8466879b10ec21f8f5a875b227c11a436781921a0213ac9f904ea2b8a075c27301d6183a143c8a1096a12fc60d404d809a1c1a113c04d0f41072602687dc838f013444d419f931e44ca083c7d10fd103e62f9823906ce3d243e887e914dd01e61258ec080b30dd42e2404d809a15a407c807900b2041c71d40f981f201e4026819f0ad215b40ac8cee833f01640cf804c81f301e402c804d01f2359c0cfc569020f101c90740ff80421bf2030c061003e00fc0ce81a30a3d03ce59e87210f5901e603c804d0ad2483c02c40798826013403c8493090e16fa03cc059009a11b403c85690926483c6bb856d07f20f3467f407980f2218441c8059009a15a496c920f0ada0fe407940798a36145c28c958700f211cc238800d01fe14d431f83e1107621d408383fb01f2016496c8d80820f016402685190a2a130c07c8d5d0ad24b646c0856d0d8633546b182f328d209146aa40af8b6e1332042c63d0add0166057804d0ad2041c1fc849300b2145c243943b091a02140cf8d811b7239bc8228e2e833f0134249840107f6335467780a70a050216026856907f21234a1d84931aee33fc73c8e7d010a0ffc72880a71c7502be0268569020e0fe428c8515015e067ca0d848718a2005c00d81c70db21b5436786750cfe171cad885a10866144c02a8ca719463bfc2ee8c6c838f0fbc083419f8b863144318801b2b7647dc0cf40af809a124c02c941b015e12340e38d851cba021474741c7809a123424980590a2e470c243826d0392071c6b58e271b42411472541c98a2e36cc6bd8e2b208a39a20e3c0851ab2105c2de8d70815f041c02c804d0ad20fe4249848d015e18ec289804d1ad639547138dd90066064c21f81c710fa221441b87b10cf250b47198dfb0afa0a1c2d340af887a02bc6a780851b6506f647e85ac815f146c21291f5115621343d88749037a072439f855b015e2e1c916410781f2013424681b3009a15a402c856d075a101c2088227091a121c0838cd519de33e4ac780f2820f041c1e681591c750f3620581591076564c7324107809a15a428b85190a2a35dc6b38d811af635c420584d7020e20ec31f8d5d10ea22040ae84c30a0a358c35b870505e61a3a113c04d091a01342b4856d044e01621d6c04d0ad215b424683ad044f0f346bd81950b55041e28d8517020e089c2a888631ace211c0538d6b0876562a1e6c1911cf2056468143ad8a2a2a8a1d5c55323d9071e28b8515032a1c5c28340f98926)))) (q (q (ReplayFast.packedGroup 6 0xfe4010872b008e08a42418d75091e1ea44038a87094a0db2114c5f10bd60084394872508fe11644dd9284841b00841bb87290e4a23f42af80210e56333c20641ff8ea21d643b093bf10cd067e33f819e808f07fc79680470ad907fe43280f122c5074631b802682af1cec75c40f18c7603c2088c783044103c62b192d9082203c40ab81d10812144c1e7801b222e55cc00b847f08d60444905843503fe50ec4a241ffa2ca11ac91184c528764f2469c8a9f05363bfc46a820d03fe1234241834300ba01e4238879d02b23caa106c43f138107fe11d90cb126d074620885ae831b1dec3ba8cc082af10441068b830db61b4c07884110ac60f3c00b92d90c760b2488b827102ae10d493e4157a3d609a414a846a82ab055c0ac916081e31044317914b082218bc0aa403981e200e20becc931c362cc2087c4e11942085a076d2bb0d722cfa06ac0532379034615d865d057d0306076808d01810166162805905c902f68718e4901ad02ee74d90e2816f3adc1258fd0813f0b9c174857281132e7c1ad4027813e03440e88026805f556c581402781a20fdc04f802f011242d474890cd04da03ec01380b708221b8c2b295af2b3a035c28e86352b3e06344a4848b015a45440eb80bb220502de01781ff017a0a5495891c72002473c6f4823301aa0bbc05b40d589261b8a068c3f7013e00bc04490cd01f6009c2e980d523d2043c137854b01fa0344ad5900102f20b3411c80d681a34aec9c7817d1bf21bec73580d082fb065c31a87fe821f0224ae240d5811257141fb809f011200bc13680fb004e035c3cb8e0f021e490c0c6851c813f00bc14d802f0112159c14a8411287e53fc85a8e9104da03ec013809f0f1a035424991e9090e4ac416282f32b3e0adc28e8eed1e1e490c0ac829881ab243c2e08407082200bc13680fb11e60d641a3810f1222472ca4f82ff07961224273851d1dda490c140409f805e03ec044856729aa53fc2e089a7052a1044a1f90b51d2243341368027013e2aec1a680d509be043e05e94e881ab567c4a4817d100a122417f409f805e03ec044856729aa53fc2e089a7052a101c208943f064a42d4748826d11f6009c2e9835319a6027c187823506f60354087875d0b8a18d2087c0bd263e08e42058fb921063a3421d8d891b1631dc98683b5117103566de880f015a2f9c98f8ac8813f00bc07d949f016e0f2c27384de81130a9c01780890d160f6a044c2a70796101c2088325005e02d414d938f0bd617c41fc813104da03ec47d80270ba609bc01092e5013e399c14a835b01a23bb406a8f13021e12241148088821f0d6c24a898705fe23949a14089858a09b407082f109120ab482d843b01120654a14855d234503561ad82c506b24eec97280210bde1cc44d489fd0a8a1bd41878987021e0ab427a80d5087621e2153c2a7004217ac01785f104da03ec47d80270822101c1e583d305824b9413784b7013f12b4216809e896f0b94180836d0f2d0b062909526854f008401780b505364e3c2f585f107f204c407d88fb004e174c20884070926122437188070452152ca428797164a0a1c78685fd01ae52041538fa881a32c9414393c31e19009e246802f004e03ec23080d105364e3c13684eb0ba6152c25b8511031a0b042088e0e896f0c7401744a9a93217c46cc840d0bd90b06a5d8a8514aa186c2c686e314110346013802f01f6159c203848f063a12341e584830a2253fc74890b5287e477499e84e909b6225c06881cd03ae019414d938f01a2433419284eb0ba6164c4838353058208ac2e2895509522d445b08a6b0b3e2e5a254c5df216e2162013c4a9004e12344cf44a9891a009c01780b50536118414a90b5017a07fc2759231091e229c0d582e5060205e40cb92bb133626bc2ef929e804f00bc23080b5091e53fc013848d0536164a013c0b529fe17048668295292a123c0ff80bd259a0c9427585d3134e0a6c013834d178206ac52781790b8a266c4aa85df253e0ed45714027817a07fc0138352894f265c0bc86b4890b07ec341448184c20a82239d07d20ea10f47c3447188e24a6479a4471a2ce10ce0ac807988e23f5c03c863b086501e6807929900f110ce2b1843288e3104c7608fd70822092c807445183660862219c5131fce08f49758ec0885708049c94425843e23843a2830c88431084485933088433b646458eb887ef0a6c01743d7852a085a1a0c0210cf61a3495a41758f021dcc7cd40b783fe2e7401080b702ea06ca197c1eb0682205a10cc21915620cbc34d8a8c865f0a745598ab1065e273c10c86b721aa054a197c219053e2acc35b832f15623a2444688d3084a0792197c219117e22447448ab084332ac42198ab30efa0cbc10c88c110661d6c210421987ee2ad4558843304320f5c25a8aad097a2a7419783c9124e1a9c1928ab30efa188c2c6954908e2177c210c29b15190fde1978ab107ae12f454e8433156617ec9e0432f956210cc55989cf156a0f5c25a8aad0d4e12f454e87cf04320c943be892700da0fdc555842b0bf645740658a8d0f7614343c588bf065e188c238858d2a910fde0368ab108662acc55a83d7096a2ab435384bd153a1f3c493953326e629dc2368479238a2abc52992e10c222d4c55b43d784320c9455883d726d62a32197c53b0a7a343a10cc45108422a342198ab31562) (ReplayFast.packedGroup 6 0x120c895921f216a50fc1d7c3f524f9012e206829f05360d6c6ad94e90ace0a542d79165253209b40258e9b0eae021c827404b85360d6414f85af2532038419294a30b523c4c7e491011ece465c818804b07860ebc727904e86ef0ccc5a241eb872a2a220cfc1eb03ee2712079c783033e545ca8c86a501e61b820cfc02106ee067a265c67f1bc9131e12e8290898b07443cd44c38a22137a042c46b0982021225bc3bd06e912ae100842b01b64a2a254c0f1086d07be0f784f128c1129600a801d04562d2a24dc49b144a0a6c2528c588937316424d84a58d362fea24dcc59053a054c62d448b8ab6470201ed2e5007a395a123d3390492091c759447789fe1d0223ad067212d11c6353937288b30934122830c85df41b482841ed83da02ac17741af868a165440f83bb0e8a1b120d4c20102f2363406d81ae834722cc37b80510c0a1dba0cec96328f5043e0cb94e1032e53ec61840db81ee043c06d829d12e1036e0878dcf033a068c05c803f08d200848ed80db03cd043e96c81a3033a00e40d480a102320c94009846908e21d6405a865f01b6079c09a8489021e116487140db804200fc06d4471a5b2004c2348493251e1b743c5849b0c4a0c9a22cc5f300da3eca228d09d04963d7221ac245049a4342216c1fd03f62872214d2870e6e011a211c4831ded0f1e1a183c6882f1bfc4b4440d853e009a0a9c59502a5100e3bb93b687fb053498143f783ae215a1f6c0210fe906363bf818c822319fc08841d9807e07621edcda308d50f4e010890c809b186402643c783ea46ea1dac1fb25c10e7e157929a86770cec344437f87fa28e2155c5c705550dee53e919886e300843634213842629fa1b1c37105fd0c261b18fce85531e9415488b70142495c9ac8270857744e498641bb89de4c1a0c8c4f9264905563b994f4826301cc4f840af8ee63d3a03fc6a71d0e1e24a3681bb0cfa4ad42b7406b853a03c40159541008e375c3b28413052e0ffa015c0f100d6104c01586e3090e1234009928101ee043c21b92811266035c707807f05424964a7e857a80ff1e2c226851c805700ac14d80f100d61b8c2498413086e1234904807901ae3ebc0c88450805703c40358413250200840158789055a0a5c6e69526805711a401080f100d6101c20984370dc6121c24684930ad200ac15d807f2412011c03c952701ae3ebc150819104e60a0c7f880af02b501fe499878b036601fc10c84290996035a081c0eb2a4901ae07886e30ad2124c243868527f650ec1e7848d002e006c035878b0dca1a9c69c81b3076901ae371867f250201ac3a89209008e01e469c87a712fa248c28e81551e5d01ae69a92810dca23fc35387911a72011a015c1d11aea159c9079165079e005400b801b02621234243802b0ea21d4c3938633216a56ec235927d07ea0a6c255878d12461a1436b925924122682015c131090e159c1e7802b002a459490780f11aea339423f829f04da034c035867f140e0e7c30e406b853e03843b2905d22023d9c8188fc923560a6c1e381032a8225640358cfa826311fc2248567241e03c431b846b01c209b409880a706120decab6876520ba440485191a108063f221bdc63708d6159c09880f10ea20dec3b282951aea459474d87830e9e0c24053920f06fe120c255844303ae385a1bfc1b312fa06f428e8b0486f711fc098830907da159c1e780150c6e11ac0788d75052a08d47164309826203c46ba818b082d04c631b846b0ace0f3c00d801708fe4594907837b0ea6482c2e184352b760dfc184872902623bcc1dacc6b04310dee23f863708d6159c1e7801b002e45940788d7505360dec37187650f2d0dee078856711e61abc90585c3086a56ec63d8509130e26a218ec68b0fa90bbe2ee87da859717743b88de0859317746f042c189c613840eb9224857317242e68898805b22948e89294801302b412e8270800b1a942ce923280070aec2499299005a000c7cc80311d6d000e01682bb01e2002401882c11f1e19148f28031089200145688f9105723e2c22984071f1a26942478f971f2610e400142c189120aea004d29905761124078802d1d66001475784891d5a0b0475489b70012379c16542c18892114c2038eab134a123c75a8eb108720b22016c2bb08924a640788005005a00d47758ee705820fe42038ee31dba002441d91f10596122477042cb8c8a126423a42c1a5320aec22480f1005a00d4775848f1dca26947748711087e122487b8ee31dc21cb41608edf014e260461f42c99d6e3aac7588ead05831914001c0050006131c23b91ef08450afe94786090c1a56c215dd29923850ade0fc83b310621eec8ae883515b90ab630192d283b73f6c0ed86cc854f4a140234195832a086214cc10105a2380a140c4bd16aa3d3a11dc43f043108362d5910305c20b2c83042039c4a0c947048e0e837b06cc955821881db0a4c1348994807b0c74101803d00421ca4392872b037a03b489587250e520c740de803d040600841bb88da837b0a7c47e9516807b00f418e8047007a02d410181bd0262083401083770be217ac3958cfd250a021c53a896d071e26bc92a8c56807b0834010837704761cac01e423b8e4a1cac952420d8c620832114c1f70e022a52106c7290e4a23f4010872b095106f6394872507f20834114855f037908a62f885eb041a)) (q (ReplayFast.packedGroup 6 0xd1c36e849f01ee0a6c230840d01f609c4900814f06a60c3c7468f1302a247240bc899b26d62f9a0a8c0fb1e260a6c31a80ad1dda475c34c414f81e243dc1a68abb0226150c17f848f221612245c28eec80ef03f407780f70536006400d80f1081a118402a8047053e0d641ad904f062a0c5c0c281e7052a09c414780990a261e3202ac0fb1a25006e2498019080e118420680f101f60a6c07b801b052a02d49c7848d07da1a2c9bf846725764e6c13881e90f2e01e490084731cfe03ec14f8dd71e1a0a1c592824701ae10fc782401b80ee0064230829b081a0a7c14a805503c248041928021003603dc2498569080e03c407d83cb091a121c34295b506a6060428e90e31dda0c3c0a8814e8303370c0c0949e82a336f44288a7924b2012421e82d12051053e14d938f01f60a7c31a89b112aa36f47d192590fbe1d7a03bc01908c20a6c206829f052a01540f09201064a006c9c784930cc603c4243846706b20b14179921f091a01dc6eb8b251e1a0a1c2fe818d290206bc069c5dd0ce6177c65f407781ee0a6c07d829f01c23bb422586a10a3a475c5044055852a0a6c00d84930ad20064203846101e20a7c03b878d090e26f434783cb091a0a54230829f05361e344de80210cc603ec17c879700aa137c9cd40778032118420680f101f60a7c940848d090e078490084e100e7147406b405585364e3c07d829f1e1a0a1c3bf81af0ce6035a00dc493091a4ac200cc0f108fe034c290804b0536153c03993fb0da21234243856909261a1433f86d7079e005400b801900360afc4d380fd06ea01540d6896f1896488c155829526ca0d4c8508c7080ab11fc15f86d7134e19fc368829b01f601dc0eb8151029e56d402a85d523aa114c27486ff0a3a02b48c58f3f048a435a0a8c29b064a03ec0a88315057638b203bc29b08fe034c07e83750f4e206c155845d03160c8c1a9407380e6148414d80f10a9e43dc94780fb036202241a9804b064a11fc069829f01fa06e403b83931a7223540b188b103ea2db462a83910bba43949aa8315189e05e440d4077837201cc2a78521053603ec0d883530d5203c487b928f01120c9415d8d0d19a6053c03b94f9098506e6039854f0a420a6c07d81b106a61aa407890f7251e022419281b90576334c0a7921f29f2327c261d5a121c50aee69c82bb02c506e607e80f700e6148414d80f10a9e43dc94780fb036202241a9804b064a11fc069829f072634e446a81631162130c18a831121ca1c6c21f85dd21c62e4c24781b8898711fc0698521053603ec0d8835301e2153c87b928f011203f41c9807302c634e419288d5116223e45f38a870316546a1c9c14f11f20a5475e40738a420a6c078854f01f606c41a986b7064a11fc716830f01ee000cad080731d1a4842039c0fb06f601cc7718ec51e3906c629080fb0a9e03c41a681b10a8238b20d8c54f0a4203c4025928301fa03dc2a78521069a03c487b829b00960c940d88d3902c60aec705829f280e0a542a486ad03c10aee46a877511620a7c9c78a9f0776154427f8393105a0aec3e58c551c52328a0d8c54f0a420d3407d80f10d4e06c426193990f4e53e48ea8c9f21c5130e0d8854f0a420d3407890f701f611fc0eb84c30906327c2a544c3ab6a161c229933b098506c607e80f7036203f429080f10a9e43dc07b8e0b069a1e9c244944105fd06c60eb81b1091e1efa2a8c29f0bba511463a8c548a9f148414d804b064a03c42a7855906b60b140c2848905e2487c94280f7053e038413882950b5215422acc54f0a420a6c02580f1053e03849fd848d090e124c90f928506b60b1417994e918d60a541388aa50aa343b4350454f85b214821b4c04b0e360c2477c830f04960da22a5d0e30a830a5431c452181f603c42908541250a151614a83fe8a8303ec078847f01a60a7c3718d3527f61234243867f2a4e0a54ad0861d24160674138452181f603c43cb451f81e21b9228dc5fd11a1146656289812145145e14187328a2b392424487a68a27123c39a45078ab6086a282c30f077a0efc8c4408381064e1c6a14503a13242ac21e8f92848f091c7d74501a832361c29944f589ea14042b982e91d71140617382eb1dd513d62d5948d05da3b6a273c5dd09f24bba0f4c1b3037a08640f4815d18d5139612f892a89bf1d643598cdf12c24a7416144858bfa032424244db867a0ccc5a0405781ba015a26bc55b15e50f5620883d4899b202464a4465804201042f440e78862041459282870ac2537c19680e686db17ec1b6438181961a021b6c7770c450d8e1b68046860f0d2c1b142a5854a0c1c1c043b7876e22fc9ed446389f64472204c0c916e10fd609d842487e7574c02583c0875f1ce43a1862282c7058c232426d819247ea0b1c1631299012e31b804b040b074423540bb877a0812025c40d0ace0f3c00d804b0176103414f847f01e20afc9058a732b7502ee136804b081a159c14f83cf002a459494c84091c02552485a94ff07ea17044be82952562147405d426d809610342b3829f079e006c00a9165053609b424684830a824a3c53990cd216a50fc1d7835308c60fd41f9845b0f4e075c0e78ac7120d118e2068462875f10342b3829f079e0054246804b0a824a3c00d8a73216a50fc241921f075d012e2068567053e0f3c00d801505360d6c1ac86af0096) (q (ReplayFast.packedGroup 6 0xf5c10b81d9011105e614e862d0c7a4aec59f928111fd05ae0fd8b9522b905460c78ad2829f07e49fe4135a44e02c43f685370d55041e1fb809903cd03f6064829715f103ee31b800b040903de4ff89f909de27da07ac00b08d503be10680e1858e01e417382d120bd034e1ca865a819f157424540b78046005c27240b18e26135a044c0f512e6476c4cb4077a8460ca202ad2bb06c500be1558b90803752ac6184019975a40e2005c02f00ee002c02a801b0032101c230840d01e20a7c0588cd31bae3c3404d829b050e02dc19288b1011102de14d8429052a25ec0fa9481074a3ea2058c0fb05360d6446d8670805f03c400c840d001600bca1784072732073c07d90e5052a2a02017c0f10032103400d8055001601dc14d840708c203ec872821d01fa03bc371832521ee0a541fb834703ce1b743b680b11b1627d453780b70c4222fc448802f03ee0552017c02f181902de4fa85fb1816053a058c0b70162362408393c323a502de05b8be30bf617f459140b7853e32ac25a8cbc816305ac14f88b10112328c598817d192604f440181f51b9102260a78be280ef006c00c80f101121b8c94790f700ed022606980890016015400c8461053e3c3405a829b271e0a1c1a19481052a25ea044c00b00aa006c00c8407081a03c407d829f0d6e4a1c39b82d919a63c3487285950eee0a6c187861f050e0d6c18e88c1271e5162005c019080e03c407d800b011202c4ada80b701ee1c6c21f848321c502de00c8407011202c49cc81cf2b6a03c400d86e308c2084478483f70a8603dc14183cb08f210bc49a40b181a6022602a829f01123c3400585dd01360a6c14380b5271e0d0c9678831112202c425f84b524e613ec55f40b180aa0a7c0448f0d00160a6c1438343259e20bc45d801908c202c425c859506da3222058c055053e3c342ee809b05360a1c967883110b6006c00c840d0e6a00642308c9500aa14246588dd5052a2c9204dccad25e101de14d80768113006400d80f10dc643dc947829b00ee03c400c801b0dc60a6c192800b00aa118404485dd14de07d4a8a88311052224442d9257013612d49398c8d08724dc414a8b2a8137002c2ee801908c203c407d8c9701ee0a5459a8d011c3610f410e871a81130a7c02a8089096a32f4078801900361b8c14d89f50eea07d41928461081a03ec1dd882d106220a4409885b24ae026c2478fff052a08740be409b803603c43718325053e026c17f834d05462eda04dc29f00321184649800b00aa006c07880fb24420d4c07b829506d22cc421e93708113006c07886e3064a002c14f8cab194613e42ef829b1831002e00c801b01e201540058dd70dc60c9487b840708c2103414d80f7052a36246c581072a2a20a492b8695007b474c532827f016d002e00d8019080e1034078942f0536002c48b83590e6a00f45fb400b803250bc14d91070016034c14d805500360064203840d01e243dc067810680170a5407e8019285e002c02a84070112026cada8a810912336204dc00b052a02241228019285e0a6c883805500360a7c64183590b2a4b448638c870e2610d2044c019285e0a6c8838d8901fa03dc02a801b080e118407880fb053e03841278595011231fc6339357176648dc58c4089892e0fe487b93992b6a2a0409a81d70e363b4c76e90272016545441f882d0f621f2c058815f030e2a9c26a94a88017015400d8019080e10341fc80f101f60384044824b049208fc14d80f701fa054437190f702f2125ca178353058a026c083858f052a2a0438d8ef525b60fc43f3800b1c79026e0a880f10032006c07d808901ee1b8c07e80ef00aa101c2308295013505e614a80f10032006c0a890f70dc603f407780f70536022411f824900aa101c230840d01f6026c0838d8b259e474c41492571c36318c05bc4b518bd026e11f824b02f2026c7b88f01016e0fdc21e81e709b23d7204dc09b03ce0fdc77d8ef50022108a04dc09b030a10f40c680111ea613647af418d9e9613647a341859d520044756409b8136120c4288181887a3d5a0bcc24b087210fc75b8ea11d563aa400883f71d5a026c0f341518536022411f824900aa0064230829f01a63c34143859503ea5454414829524ae2c9470d84cc81a70a6c00c80f101f650bc1ac85448113015400d8019080e118420680f1053603dc04480d30dc643dc19280cf020e4a5c0294107853e301463e85df096a13ac637872d2b6a11e463b40cf8032006c078829b00aa101c23080cf020e23442fd85fd052a2c3a083cd8908c2362c6018bfd122e56d42fd8c090f2a11e408340cf81e2006400d90f7251e1b8c07b829b08c210342ee8309087e10f40a881790efa0a5403b8b09019e304a0bcc0771855054619284610bbe23440a7c5fb0bfa11ea069c29b00aa006c00c8407081a03c414f814f064a0d6c1ac818519a6123c0978dd71e1a0a1c39a80d2829f0a6c07d829f2a4e0a549688b251e1a146c143408981ee0a6c02a801908c203c407d829f0d6e0224a938247052a4b445928dd71e1a0a1c2fe8053087e0d143738fab01ae142c9c7408985361adc07b805500360064203840d01e20d6c1ac82c5030a334c178848f0912375c18485470c8200d41e2804880ab03c407d80551c5901de262808880ab01dc078805501de03f414a80190036011c1fb81e701e2) (ReplayFast.packedGroup 6 0x276415b845f15b22b8c543936a81173b6c14e862d0c7a15bc025823f0aae384404581651e863b6c7538271006a198479c809986e643b2045c0c9011607cc074408b81921ecc196925704f6386c1288b5b04e2117c0098b570b32065a026cf4304e60a0c783926f052e002c4fd829301ca053c5b140459c1e012c7a180891db608fc2ab951b1c22002c30a85970c2e18642c7859501323c1c664804504e60a2c0458197020e0134071903d01fa3ce41e180a71e6d01360258f430c32185c2ab8ce9038e1ba44d38f451326190c026895f01f9041e00587b310520394385829313dd038e32586491e2a045479d408b9c1e0224708951b1db6155c11f86150b2e012c7a186170c32163c2ca804504e6002c04c8cc91d4e3c1c045834d23aa3cdc1e180e301fb16dc10487e50fc61f9c3fe80070a0d038e07e80e31e2903f61a68f0705e20bcc2d58f450a62191479c8f3b042e510487b93be81c7191c3428f44811709cc005804b1e86185404c8cc91d4e3c1c674829306b20c0c1878f150116038c327864b038d038e81e8f39035a16ac01b81011cb5022e00587b3105203943858a1c808b002c0258f431db602646648ea71e0e16dc1048e9b03c23cdc1de8505077e0fdc78a808b280a0d2c1188dcd008a1ba407187e70a0e00dc2d580db0751038e1e188370fca0f7c1ee864b01c636a4577408b878608240cb834f0462265c6e6804503b21ba42d580370202086c3f388370f1e0f7c1ee808b01c64cbc56a4099850603e41a382a1032e0ef43c5834f132e160c04c40f985060d1c150834b077a0efc1468583020d01c63c4818925020a5c099405580da062a028c63b0f0a18dc028845f052e03f402a84eb01420a7c2469451124a4bf414e8013091e088449c840707920f4c03888670b8a065c4cd83450bbe1dec3cf89f91bb62b8a038c3ad04621c8ca95405181fa0a7c492805500a21a2c974805501fa1a2c14f829d00260d6405d848f05fe0c441d440518f460154284829f053a004c0c680fd00aa13ac050805100e20ce4114833f1852068c50e4071832e0d140384051853e0a74009818d052e03f402a84eb014201440cb80710bbe1dec13a407184522d840d189ee80a30a7c14e80130982063414b80fd00aa13ac050819b045203e40388a17143228742cc84bb0a4a388c4bb869100a101c614f80a101fa0634009829d00aa13ac14b819b01f208a426081a31606307c61480c900e205bc2cc87c91e623b9c3cf894b269229a480141a380e203943dc888f19fa14a207cca99152a273425d807101f1066e2ef819b14ae2744565807119b9066e2ef8701071e0ecc41887d9248a066c0b78a3a831b03f414f89250f460a5c043801304620a741ac952681fb143c02ac0b50c6e355c14f818d080e004c07e94511cc21bdc9bf87350f0a124c345939b00aa219c077418d8c6e4fec39a416580260d6a07ec013053a07a2043c087064a0a740d84087810e059414e800b141e07cc5fa806d03162fe42658bfb0ee63e745f880fd01d21ee4447852d271249aa07ec00b01fa283a0b2c29d02c9062e15e8e8882cb002c0438a8b141e01b40b2909717dd05960438a8b17ea002c50787b70f6a1ee43e59253111e4ea47448bfb17f21aa431d8bab16ae068c0b2842711aa15dc5f9408780160ec4043818d064a062ca6b8a23154601b40d787b9105e0ecc1dd838f0d920d345b641a38c6e068c22a418b810e002c511806d031a0c941d881b906b6132c62c818b23f506e6043800b144601b40c68325069a315c0c5947c831b021c0c6877b0016288c17e818b8192062a0d7caa3212e30e20c6c18d010e315c3c495b2831b0ec43548d470d660a9a043c1b926d607bc0d792850d6606340f781af016a021a0f7c18d03de18ec1b541ef8372177c275818d076207a2043c1fd0f0206e41dd883111224dac2ef818d250a021c2bb81ef09f630da0f4c6372a9a0d6a0dcc3b1064a06c66a381af8c764b7a0c6c00b0f02058c1d8818d1a8e22c43b2936a831b0ec43c486a9031a0c948ec863b28390636005878102c6177c45884ef186e002c3c0816311620ec49c490d882c7058c512418b852e2c320b1c18b03f20ec461f8b6b00da0bf41dd88e9038620b44188c450f961eec0b39097031a058c5548c530d4e11e49e4850b08a64ec20c6cc3f1ba631620c5c49b18b9004694c8edb210e0044846804b02ba41c2008d08725323b6c008840101e20222008c18b091a00440c584930ad2483c0c68f88831703c484781af21121c440d89087002212542e98735210a191494c8edb0112224c3338c5d11861b8c41b8d7d048a420482185890a2a062a0d7c48f035d06c684392991db612240be401188220fe420390810362422404485d3210e4a640d784930912423c39a90850e22004424c951b0b0e31ca0d8c0890ae2421c94c8edb091a423c24784830b5625fc84241afa10e4a640be8eda831b028484481b324fe08ea044c18d25320224845418d831a16aa0d6c0db28bd063694c8f4102b2461a0c2c48f0b5505f60ac85aa8113383c025918f0ab63d04018951b0926122424791872322460c2c38dbd0e6a1c440be80891f6e10fc0c28407031506168bb849918e505f68c8804b231e1c448c186450ab60b1433788cb0fe2141a044c0db0086012c8c7802104d643d41cb917b0126))))) (q (q (q (ReplayFast.packedGroup 6 0xa446048a212a9102be24c8185180607ec5f780f3181202bc44787b901d2032457d829701e904de2028c03030a301412084bd17de49d409b885d0b762ff41f1829a880b061406487bd16f50dbe12288e0826f0f44602818518061df40fd8137053730140c28c0324ea334c8e28ba284831df4112c1fb026f4d6c917406f844a01ba051c6010e5901be5ad836f16b2028c1208b6109f204dc5b185dd00ee198c14d92ef0aaa1634386888f0f72223443687cb074a17e42fb87450efa01bc4a7895300da478c5bd80a50152070c06383a316ba1b8ca998352874712d40b0874d094501be5ab813716c6165c14d8b5700de0e8c4218b61097a10121d1c29b16ae04dc5b180f316ce1dc44478f4f16c10dbe0cb813716c60a6c0a98b60826f08945ad845f026d08965ac829b03e62d841128b6702aa223c3dc80cb16e10896079829b00da2d840cb8e89111e1ee414d81f322b904de09b8b56839317742798444826f2d8409b829b1e9e223c3dc88f10536032414b8ad6826f1de43b98197014703cc5b3408389fa4b7444588c724a6222440c88950ee60e8c7f28d8f02da0894376836f01461c7432381370392020c11343ed881e0f4a041c0c7010503ce1f680f2878b01b40f040f38cfe03cc4c986f10de60f1407a40f3809618dc07944bb80da08fa017c5c7005d01fe2d2807e896718dc67040578c22015a1fbc1cf07ed0fb60e883ec895b03ec93c449fa5323dda14cc20f0531126e3908af482d305a499a449980da06120e2c06f0389076e35981da87df156c96d83ef2629125e14882a089170dc4056447b9982237c65d42df85be11ec0cb4481a5724f9223ec9bf11c61afa23dc7ff159a46fc36091b088e7087414841c9874e03240e4446b86960a4c11844239aae108a234c24b1d95022e02991b68017002c04540f9801603e20b1c00b02c503de00580f681cf002c0734021804220021c0c00b0701119e010847c88c3002cadc4131801604c20cfc00b033d021600580848177002c05d442d801610b20edc02103b50ab601082ac80ff008403f4455801650c2076c00b01d9112e0058480886b002c34f443180422d32217c00b13ad109e005899486cf002c1b344238042162a208c0210bd1037e00580de8753002c1d4440d80421aea1f8c02119e1017e005805e87bb002c34043db8042184a1ebc00b28090c9e005832687a7008486943c580422c8201dc00b00750f0e0058430875b002c51841178042045a1cfc00b096505ee005817a837f002c0df4241801609021cbc00b0be50e4e0108dc286eb002c4bc437380160f6a1b6c00b14f504ae010812a86d7002c92643698016517a1b2c00b26dd0d8e0058654868b002c808433f8016272a196c021073d0ca601089608647002c513431d8042357a082c00b02090c0e00589b285db002c62642d980421602163c00b266d0afe0058700857b008442242bb804256c210bc00b042d05a60108168856f002ca6542a78042476a150c00b05410a8e00589ec853f002c4ff429b801627ba14ac00b13d50a3e00589f880530084014428d8016282a13fc00b140909ee00589da84eb002c4ec424f801627a2124c00b13bd08fe00589e28477002c4f04233801628ca114c00b142508860058a0e8423002c511420d801628da104c00b148108160058a1a8407002c51541f5801628ba0f7c00b13f507a600589e683c3002c4f941d9801627220eac00b1401074e00589cc838f002c4e941bd801627520dcc00b148d06c60058a02835f002c52441ad801627920d4c00b1459068e0058a148337002c50c418d801628720c4c00b08d106160058a10829f002c50f4133801628f2091c00b13ed04560058a16820f142c0d440fd83aa1792071c0010112092c00840a7a0fe092c8b8404587c64f22013c9c3087e3d92000c0011e86012c31b8567004e3c9c8b289a28003011475380011e7e10fc07880890aa606f42498f3d1e8a1af438884891e7619146218365118a3c1c45692032a363ce4141819c800312347a281851db603c41768000808b029c0788edb2a360004162804d0b560bb40228f44809b002c02640a784063c9a026c0db2691011602082c50016123424985ab01820b5478a86570d3a0c3c56181d328a10006044800b1db6383c708951b0aae08fc0258f43008a0134000827305063c1c79e80a7006e001c2d587f905e20bdc45a8f450d7a1402053c04b1e8649bc75385b70112155c10d87e70fde47cc3e18259119a003c0408f392b7206b40c381230b5500060258f4301123b6c2ab800b068e000475392db0fd622b449d8f39011618f4316856f0096026604c82708117012c07c82708003002c00082a1280a0ef41a583f7046614ec2a1866b1e1a3cf2000ce9b01c60d1c1358f0701123cdc2b8804b1e863b6c31e862d002615bc79e808b1e72029c46687fb23e620f43f3850700024acc59240a781423a6c1a3800b01fa007467182310696207405340fd8082028400580210d9a0a74053c105050e0cb4072408b8082004c01080930b961b3422f9284809b0114707804b01123b6c11f951b1c22002c02683471d36022c15083bd07ee029c5c940e3950e3cf2053cae5001627ec06481fb01d21ecc3dc9257111e238439e852f095a4882045d51b1db602247088e0f009601140268e9b068e002c14e808b15ae) (ReplayFast.packedGroup 6 0x4a641928003002618dc2498487243e4cf404383f9091a0aec2b58407000a087418781630032022c2814087804e0d4c033835b0f1218ec9158487243e4a640438d39091a019c31d8003002618dc05782408033009c1ad878900ce18ec1a9922b0cfe124c94c80190471022e31b8003002618ec05191c300ce18542ab824b0b36259445487f10436006416a8468802f009c1a9835b0f1218ec915867f0006004c31b8271145209a400b801d0116121c2468213055a0e4c93d408b804e0d6c3c4863b06a634a4915406ba3f63202033c06b0c7618dc001808b013202c49758066816301ac31d86370006022c04c841300cf092c0334099802618dc1fd406b853a009c192802b080200ac1e18027064a01ac1ad936b030a2ddc1c880f3190101c608c81b280d70b1494c8003002618dc30a8f691d5e3d5477185b50771009e0359299000601c40138047026e00d2013c63700260e24013916a80e301c41268637000603c4029808b0026028c038848f02b240e2038c01300064a6431b80f11146004c31b83c11dd1019e009863701a9018603380cc800703c4001817308be4baca93829702e6117c001806126a201c4a51863880c3000c0b9845f25d61e5a001c1790c760a5c0b9806108be4bac22981a10d0a0dec1a686390a32004c1bf8003058a1adc0f185370c6e185487280b101c501860b9863b08be018414b92eb1c5a0d1c04c406182f218ec14b81a106a205cc192845f0c6e4a0c03080990d4e235486c88b10eea08447908b0c813305e414b878902e6181c0098637013215ba0d0c1730c0e05e43c480130c6e0a5c20a809911fd06161d988310f764dac1989391040505e60b9845708a618ec14e845f25d6004c1ac835b294638b418b830f0c7a0aac18195e529d105d60098637141905ce0099201284d05965388000803318dc0b2843f00320564009863705363ba20b2c0130c6e0c240b289651d3e0b5474e4165849605647bc416380560c8c8e9815b80da0d82073c4fb08e902ee162923a8123031c0744013a532004a042c9b9060d004e31d801280e724241a5886680c32fec62c878102c5017e06d8e7507d901463c4834d1b99004e0098073012202ec020829d06b202e402f831d086202141928407285e0194a0080c31c5a01441438105013622c4030405f812201cc05d84310172021422f829d01b60c940508637043a018c02f801306b20d6c4c38297045e334c2438569056a4ec41a0867b20d6105c0738eed00a20e5c1b48378810b056c3a7829d00e6004c1ac835b008234a404880db05fe0c4c042415b808201cc048847f053a004c1ac8d2901b60d6c17f82af0626181c1e7853f0a7a261c028856f0e064e249428e2c81770a74009817301b60d641ad82b11ae6121c17f409180e60a74048801306b102460398091062a02ec1d4409180e60a740718e2d02ca1184048829d0f8a0104028834d065a490a07fc48d1ee90226000824b011101ce009829d008218ec07f829700e602e40bc88db03b6056c217830082b7236c02080510142124c694882708be056c1e6828701360e1c1d0407380d6010431d80ff053a0a5c1358051042e1f14230808f02ea121c24684e300e505d631b8e0f2a4e1e5c11881751f760cb483b417588521b0c029415b868a3ea40ba83dd07020d9c19d8afc81ff18dc07f818520fa45348ac81a100f2056c02341a1891e1224249916b22be06848b940ff808200d40288637042e024c0238181091e122424980ff09620ca404d4185806a09ac30a90cf080a41d48a28031084201e417384d701620612210d1450c6e185424784930962456c17484d6880b01ac21c92d9080a123c06b4405808e10cc01a4401a6d610d21f7c06d053d0f36143810501361f8459240af880202ba1e0ce9f087a3b7a1c4c4eb004e270c21d915886d34daca6f806181420144009806129262d7a19dd3970d36537a14dc2d512c9090624693fb014507ae65c82a0839b0b143ae41858e2e456c2469154819b4a6401ac03501f63cca01aced9039a03c47988f35030a01e445e87ed116a10840668ea5006a000438981350b2a14ca0c2cf35019a3a942e9848f1e5e4b0421f818507dd033696c80471e62033400081cd1e6a1b8c35e82e9032e0c0409283691e52123c47a8f2e839b000424684931e5e01e42438193006e0b9c79584af0a0d06161748000830301e40ac8046826f123c219402d80da0b1419e81210302061409b838901f607ac14e80f306ae01e41e081cd005a2f545eb815317b107ae0f9806d176a04ec0af87c724ae20440f5413780da061c1628121026d07ae2128293163504de09b85aa830b07cc015838f0676504c0e1930883030e54162818700da07ac09bc983000103567aa8eaf087a3da2057c0af1d623aac21c8eb4815f0f340c0896a8147014c18480d50876469a03fc7b70f66204c92b84248057061460181fb093200ac0578c072a82062a015c499030a300c0fd802b17fa45743dc888f1d12301c0519275031206147448c070d4e07ec662956b00fe1a14604835327d24e2460040a3830a300c0fd80fb147e14a460484eb014500ae2038c03030a117c6028153180e04dc57d849903f609049178481111a070c3e58167064a00aa120ce95030a117c6028153180e126493a93990d4e54ccada814d08da4f24600947b076a)) (q (ReplayFast.packedGroup 6 0x65a05ec08700a2047c04880bd149601b41598ada817b1e2c048811f00a2021c3be93ab01e20c94083806d1f3a0a0457083b515be2b64277846d0d4e55b43d3844307d2227424880bc823f047c02881fb010e17f41d2877d26b64f949f48d2d010e4eacad68107238a2d0a08fc14d0192021c2fe80510efa047c40188bf11c2367c0f28623048a090c52f8197069e03320a6c05103f6021c3be935b2751047e04380511122047c96e40918526024208fc4eb0c6a240437a84ac8123047c07980910472024431a806f023e021c048805103f61df40a6882b26d620b43e5817927de134c0e180a109d6014425a815f0232312c3b48b7309f226c20bcc3ef09f20f120a6c34300dd047e037805102231a6c0cb409180a2021c14992dd112a20cc0379127010d020e96e888b24a607ec041811f0e3101a60348090810f01440438197030607ba071c0ab08c5021e071806f03de021c06482930465021e02880f302f21dcc0f781fb16e2017c3dc888f147e14b49f493a9054213ac043818104cd01fe09d807e81c7014407182a11c69038e0fc81970762014407d814901c604443b4938902f2075c0e7814d052e511413384311d91038e02883b1010e038c27681b883f31a6c02841b986860ad20c1c1fb257601520c0c6a7276611e44be8181239e4dcc2e5410180a226c425f8915032d01460288ff500a20c941bb92bb0f161aa428f405183720a3c0c1805105260c22028c28f037201bc41588310f7620a492b882f1176095457181f90efe4a640c1895712b603ec1a9806d078e0bf426988e9012200cc06280a116fe2ddc84b8a6b1c06250405a810100a225947b1830f098e454212ac5fd106a0dbc12a430995c603248e28b7b168a1eec1a788bf0806065a0c1c061006a01b4147418188f21da40eb84e2827347449478198821f0604066401b827230c40c681db00362a640878b07277a00aa087c139186206340ed801b153200ac0f68cb91791006e09c8c31185210b40ed802b003613e4386888b111e213c45d87a5160e142c02f803d021e028422284192bb63a541f38430821f142c0ed802b027230c4614842d0e1a223c45d87a5160e222c46384f9197253a45e4810f29cd04e6614818d03b600ac18480b515321e4c5838313030604e2189c1db0efa06345e48ef112610c2607d85092a990c1e1998136832b19cc214847d135e10fc0ca42b98e2e1c5424f420980da0822146c2b905190986130860a860709cc13441eb8e860ebc1d586208007000c0f542ef800611ea005c003001503e600180f885db000c22a42d58006112a161c00310d50af600183d68577000c19342b580062552157c00306e90ab60018dae8557000c50442a7800649b2150c00324410a7600194828537000c176429780061612146c0032aad06de00181b6850f000c786426d80062a12134c0030541099e0018a6c849b000c146424180062fa2119c00315c908be0018c98845b000c58f4213800608ca108c003164d0836001820c8413000c1044205800608120f7c00303dd071e00181c68407000c54b41e380062e9a0edc003185906e60018b928363000c61341af800630820d6c003166d06a600181b8834f000c0d841a1800606ba0c4c0030359061600181a882ff000c5d8417980062e6a0bac003195105ce0018b3082d3000c52c4163800626aa0adc003135905660018cba826f000c5dc413380063062098c003159d03d60018b1681c7000c5bc40df800631ba06ac003185d02c60018cb6815f000c65540a38006321204cc0031935025e0018bba811f000c59c408b800604ca043c003171901ee001849680eb0d74a204067816a118200ec0410039017e00180f4803b0074246801d0a1e513caf080fb1272008e0018372803b000c03380fb01e61cd46ab937f2a9a1a1c33b80f1003a0d6c1ab82930f0e574c1de840d00ea108c02f802300e628d422d80de8047000c29c802307ca062203ac35706b60ef414983f7045e240c0148b9d2899008e00192851e9204c45b78f66803b019c05a80fb0e6a03c4aa6826b00ea0074011808f0126103c0bf92f919a203bc48080d680eb02d4a264067816a01d2028c003172e17745c9403d80060622013c09307b257849df850b034e025c91e8a351316152415382c280330b3c3774017803a08ac1344013a1ca1c4c002d0511d760bba001c00500321a1400c863b000a0a5c0139299002e43dc02880670c76000c009863702ea439438d8483091e1234029843d08a2354486f841f04590066013829d052e019c1928019050e0414592803d043a056a035d4e9091a0bfa01ec013002e000c31b8027053a4a6431d800500ce00649428407020a0a5c59280c907920a1c192816921ca1c6c04d8053087a47ec1258d508033009c14e83592532005c31d8cd3243e4d442418174802f009c03380130c6e005c3b28dd7053a0f241ac86b319a60af413882670796119a00bc00500ce18ec00b845f127a34e200bc63700ce18ec0029283052e009c1a8802b002e0c9423f801906560c8a00cc019161e09b46344019819605ac0354017853a00ac14b836308be009c00280670c760c940018435002e48d43c488290d0a0f2492b807b0dba00f412884b2800b0a740024017886a12fc03681f4800b0a5c013835306b61aa43c480170ed6019c31d922b0d6e) (q (ReplayFast.packedGroup 6 0xac3e8803d02aa223c3dc806d096a03a409980c3019217743148aff0832053200dc083007a1124012805703f6047c3e881b70a5a223c45d87b9111221dc4468813005601c403684bd23c603a406181c10386032400d846d015a30945f981af160254cc1d2814d174a1d14a3d833308e60c3200dc01b08e2017a056d2e309a2133c0f580d48107009402b81fb023e01c400d802b010602b406a8a6f0d4e4f2403683d100be4bb41f18c12815b07ec0db815509f2223c3dc806d097a12d48f1909722ba02841718a8f15162a44022c6a70089020e012802b00ae07ec0568155111e1ee444687cb09f2047c0418051036e01b419e91e301d202840e1949d0232298a056c05100ae047c0388a6f067a4e2403683530199020e01581b71f96020c05591e2810707ec0db8e7b0a5a080c54d85dd26b60e945288743269632e4056405780e2009402b84b50345015e00d802500e2015c08a84bd0442047c0a786a7040a4f241f183c3045217ec091405780e2009402b84bd0441015e02b81d3023e053c1028025036e01c400d802b0bba09a404183b70451020e01586eb0106014410283c3032212d41c581a304fe2364a99833504ba0992041c4b5034604bc19a88d880af047c0a786eb004a13bc10281b70036061c15f816f0056454caeb85dd0a9a0d9419f822900ee1064134866300be015c4ce814a80e3047c01281b700e203749c784dd0a5622343e58147025606bc5498c251312263407181c300da05040b081671bde014408c818f02360c941998083174a209c5e140e3836e038c549412b8256035401281b701ba4e3c03884dd0a56222443b820302864c62095c12b004a037454d814700da0acc015414b84ba4e2a0a3c14f040a04ae01280dd00e2137407d802b0a2217748d940dd804a06dc038812b075a149c44788bb1116213c0a7811501ba017c07d802b0bba188413485fb0452051c20c947b03920a4405087628257037402f8071004a4f94444888f10aa21dc3dc814b0256309401587d10836304c0bc8419028d05e60fd81b726562f2ca7e86e916f607045cc414b80e200943e880dd004a06dc02f8269007a00ac2ee8147083218a20a3c4071d290376038802501aa06bc15380dd0287106401e817904d10376012820503f64fa444787b9111221dc98b81c116e101c601280dd028601c410283c3005613e493985dd1116213c223407180da01c20a1c07100da053a06ec0dd04d104ae0db80d5029e089458440dd81ba01c4036814303a50376038802500da0f0c0a78cb904fe1bb410280a1005606441c582e300a101c6012801b01f604ac0a381fb04d2037403880d500564b2c446888f0f961ee407480e5038602846cb816102ce014408c83330f7e078c3b181a480e300940a393e5111e1ee407280a1111a1f2c24081c3025609a406e81fb0a1601c40b040dd836e12740fd8203151e2a6c06e802b1f9617740a684190881051e0a78269004a32e413f86ed040a00ac2ee8e730716051c028412b8256050e015814f040a061c012915300060cfa095c025036e039c015411f81e6006a043c7710bba13fc0434025833601b40128187003603cc61581b1033603ec94c802b0bba13fc9de81ed1ede2c0c5e28cb90a21009608f8a95031a017c0a5801b016a30ac0cd806d036203ec94c800102561a14097802b05fe0ae42ee80251d9e3ba424f850b117a49840a18f628257006c07d88d903be0b6419a91cf04e204ac12f8268823f2a540d880b518561dc40cd81f300da047a0c6c1b1152a02d46158771033607cc036818d023f303408f8de2831b066c0368ff5019a0d4c94c8a95016a09a40008be702ee065a0a5ca95016a066c036814b1fea033494c835300022f9c0bb818d04d2065e475830f098d06360cd81f3036230348ae92ed0f6e0f443e58cd32646305a0a5ca95033601b405a8c2b028f006c07d8685253223da02ac147029610c43df401b80aa006c0c68197078612fc0a98dfd0451065e0cd90651819063600d805500be06340cd8fa900da3fec0668c172a660d620c6c01b0786015402f85950692054c3158e1903aa54cc0d1401b878601540c6806d0056006c6118c290efa063423784ed056622249ad850d153221dc58380c30382032c608814d08324c5c9958c3127722f22073c1fb01cd01560ed81b1040a07ec1a480548307233ca934181930e0c020bcc0dd029b184415740e381c600aa091c3a50055047e2ee802a82231d8c1344101877e12da07bc2fb059a014206cc2e10b5502f61798ac2810b0be4077805080b302441df83bd00b20214028409185ca0c04028408788ee22fc473930a80df036421885fe80a303dc048806f03b2021c02880b5017a0a7c13a85fd022103de0fb805080df0244043805103e203dc037829304ea17f408080f3053e04461d281e08203021c04880f700de0a4c13a85fd00a207c40cb84030b2a22dc38f87950bce0e7c27882952712048a07bc05102220244028932d01e60a7a05ec091016a0a4c03780f7017a0a8a07bc09100a232e407b83430bbd02f60488051052601bc0fe80b5053e021c1c386ed03220782048c09104d2047c05e814d0192021c02883ef02a647142428481032e2d242c6878b069e040208fc051023e021a0a6c0bd0122021c0288ae9023f03cc08f40bd80a2021c05e811f82a6) (ReplayFast.packedGroup 6 0x4a6400683b101f6025c17882f30016470c067821b011201dc009871b0fda063c89d4097801a0a4c0789299048e025c17a868517120bd494c80f12a4e087401692d10f2e0a1c6eb81052a7e02ac064809b02124c6a04bc0f125320034149952701f6024404b812f01224a64078848f2a9a065406b40978f160faa006d299012e0bc48e182c505e603c402580cf04361fac45687ed116a1f9c41b81110112001403b90e500261c6c02a8e2d039619b429988ef026a00342ca84b90a6a0f7c320409784d203c494c80fb00d209c2047c08f1bad024e0be8000811f026c08282a9050d022e1a1803481134a640444077a53201da043c05100364a6419c80351c1e0ba4053407f954204e203bc0dd0496094a015c2db01b10096134802b011e00b40fb807f0352009410680f301260684023807706a20d3c0e38051034e051440a8107112206ec045407f84d200b40fb806d010e03cc04980cd069e01fa049c325067a12a40284087805a09a4015808f03ee05d4143813d010e4aec057837d0482024c09880b5055a4d1c204409381920e9c0fb816d044e1ecc204408780560a1c0478175027a00b403681f702ce1f343dc8408805700b40fb80a5010e006c3c083431c6a0eec418802b0f7603cc20481a1288a071a043c0a50d4e00b40fb80f30f1637fc054809306a2014403f81a1034e03c43b9821f0dba05246208087038e1f4c09080d3049a475c045408786a2014407981a1020e022c152824d010e12aa03fc4090f72223c03f809702aa05fa054c78b0d4e0c9428f40a5805a023c0fb81a908121edc40987b324ae029442a8cd307a24cfc11783e300bd02960d480af07ea04da049c6a701e21b943c58268811f023c01681f7069212fc3158e890d36011c447801b0f7210240d3834b00a2024c10980a5041a54cc02f40a59d12223446987cb097e04f49f1832f034202d40e340938c56069c744888910aa495c44688d3097e0d243bc8e1b267e0f44669820d0d2e57547ce408f83ee00b42fe8595097e1c7a043c78b01e21a9c36e817727060804149912f09222da203bc32506a204fc028404f852600b201dc34902b100e607d84930a2500b613480d1009e03cc01c808f018a2cd43be802d056629749d58325069e3e74578805f165604ec0838b2f09da498c8f1850d0232028406587bf11b22c8a01cc02d009e09a407980fb0f1603c4068806d00be030c2ee8077010e08049d59571069e014401c8af7094e0e2c94c8d18807308040bb84ab132e439401c803b1239021e03b8269009e0344036805f018603cc52b80870126037c028837d057a2bb419980cc80ef0344027806d00be030c2ee81f301e209a41d2870d09f20acc6f7850d0e8a1d0c4468077015202940e180c70322204c331891f01c6246c526833306160a6493140e3a75655c4192805105d6498a061c1f304d205cc3b980e702aa05a4446888f27561f2c3dc832516e245747ce81c3045a08440af88d902320cd2027c04f166600b402780c3167603440d6806d056602d452d40c381a2013c0d681f300da251c4a18269005a139c1d2870d09f20acc2ee805f0b1e16443a285f50bee25ec44688891bde143452d80770f9621b443b80a10152029406181c10386031c1d18b2907c6117420c9317282a2cb2068c23f03ee0344071802c81cb10dc02840e3809e07a413480f3049e08fc0c485dd074a1c3427c80770e8a1d0c44686630322204c078891f04f604ec199830b019a0b4c06ac35100a1034602781e904d203cc11f81f7031200b406285dd074a1d1438684f900ee03c4446888f0cc6204c45d891f0c3e09ec09d8458809f013c0688595069212ec0fb8e89097e223438f88d3169d024e0c38b3501aa021a027c05f012603c4027409381c6024c0fb84bf02a637f411d4093847e419458e404f81c61654072841307c611241fc8f4d005a03ec7b985dd0bae014c2ed80931d6610fc7b684831ec2161c77e820b009e15d420e864501fd024e04980671ece12fc59a40e581c6165435b8b2508263d9a071c18902e607ec1a4818a81bf2bdc1c68a5681bb3f7c7f6823d1d99035659a839514ad03460368188818b01b4127402d962a03d41248153163201b4062821904d203c45508aeb005a0ccc02883510199031658a824904d201b407a877d02a62c640799571275656b458d84db038a3e745858b110d4e041c58984ef076a143423680cb26e62c3a05bcbdd125d02ce0ae8432816302dc13440af86920c1a056c293132d004e009951a81334fd40da8d1d0581020e135843101a207fc2524071920a1d72037c29d035e080c27b80d480d30a0ca934057813e41a202ac3f900bd011612e826c8067006c19c8051025e0c9446d805504d200cc103806f04c202443468214806709a4097805503a200cc18c8084806708ac18f82b108621d8a015c05f003600ac1a180b5034222c40c2402b803600ac3c081fd097e0d0c0368e71019a20c4448803306b24e2405a82ef0a5900ce00d834300da02d4022801b0f020d0c73888310f7620b43e5806d019a07f40c382fd0bbe05ac03480e50386031427580a102be53a4019805106a602cc08e95330f56056c0b1878e808b177c458816b09da026402280b08057006c05a84b5068602bc45880de804b12d4106401b823e01c400d8a6f0106009402b81fb036e)))) (q (q (ReplayFast.packedGroup 6 0x42c782232099002e07c951b023209a412e800b01e604bc00c801a801709a407c825f04ba04bc021951b05ee0bc41ac802b001500360008051000e0bdc178800d21ca546c19b914704b60012006c00704e200fc06d800d05260ef41fb836c801b0004003805104e2036c05082f705e20c94134800d01e643dc46e8011001e006a006c00700a209c401f80db05e2005c1b8800d003a002a006c0010021001e028800704d603e4872871b001a0bcc00a8293006e09ac5c48026806f000421e8031a1da3542013ce2d00021c6ca8d82190fe6063c0ab4015801a0144003826b01f209a416a825d0d0a0144345805105e6546c005868d0f7e0fc41ac400d800e014407c8e2d004e03e4002801305fe09ac38d951b05260ef41df83510696044c0d5800d114a24e43978059012a4d92006c001002a003475c86bd02a1009e0008051000e03e4135871b2a364394134825d004e02d439a8279087a4b146a8402784d20a1412f825d00a203e400282ff04d61c6ca8d8e2d004e1efc018834d288200540008eb91bda3b82018c2ff06b2017c15883cb008a00a2013c0010036002c0bd8019069a3b9c6f69441138d003e0bd833f09a609b2005c00102f60aac7734007800e01440058271091a0d2c1a883bf077a0a4c2b480410d16483c0608487001e23b420884a707fa38b47ff809a801f01043e2821708d600da005c001000e0144246801105e609a4139800b1dd23b5c75c8ed51dca0d7c2db82570e2e064c1cd400b800209a42b48271091a010400882f30d161a1406084870cf603ac15d801706b20dc418a817b01720082003c00100a20044005800100a20bfc7748ee71dc63ae47758ed50d7a1c4c2db81290a66163c46188c9119647cc43d87c3104a3b84003827304d20ec41a580750731001e2db802d04b2095c0038293001e132400d400b85fe002c13982690a0a38b400accd9001b00045be400b84e200b4149800b01e624e403381810161002e000802d05260034138804100220bfc0058015069a43dc9df803d28820a44a088027092900560c08cd91c59003600087d6801751340bd9289253a43dc1ac400181f60034249800100160212006c001001603da000c00100a20c9400580f1011200541a8834d057a03cc00d800d04d6010434282ff251e036ca27803123aa24aa018c0410f8a11841b88cd704da0cfc0bd9205016d0036000800c802b01440059299001a09ac02080150062036c05c95e505fe121c0608f171a520084022c40700c900c60789299066e01043e282170062123c244801d006f438c1c9851c806311840408217253203c487285b70ab60224028800b05fe01dc246803710163ffc87180fd0872014c1258f18802b0034020826b00aa03c40448051001600c43e2801506e2483c29d801d046a0a4c0b84031808209ac00580db016a02e489795e505fe121c78b8021002e0a4c1df834b020e1ad200bd52f04d10056028800b08c2085c046801505fe0f24244840707b600f200ac461011a085c3e285690cf6040c157400d84e2014407c800d025e002c035400da53203c4872871b25b61fac45687ed116a0144005800d05ee004c002801503ba012200ad299000a43940e58088801b156c0788089001601dc0c7821916ca0122000c00b25320b14000804d04e200c41ea828d001a059411e82d705061fdc2bf92070222016c9488015002e0ef447c87548063000404484930019000600590c100020f5412590028057395c1e94019808a0f1c19f400180164a6400082e7059e3afa006c00b05d20062005c00b00a201e4006849300550036025800d006201e6025800b00a203c41de80790cae124c04c4079801a002c02680968097002c0288079092600ac078800b00a201e424985b1009500ae015810e80f30034005805101e2021c0269299013e024c1aa400d80160144078808b092600ac006807905ce0222006c00b001a022c32b849300a203c41de80998096141414480bc81170034005805101e2022c04880fb021a12243718039091e0b7c149827101321474226820126da4ebc3a895cd12a1022e006800b00a203c404b80a52532022a052c3bf061e14141458198812f03c40058051013e0222006c00b00a203c4006849301f609a43b1804b81120b9c03b400d801601440789299001a012c134876301172ef4044400d801603c4043400b81e24a64005800d01160bcc24682930112549c3cb80d7005a0ffc10e8437003a375c143810501361c3c164408b81e20034045808905e2002c13780cf07620b1494c826b05261414002807721ca004c7168337117a00dc07e87ed116a208c299839d0d7a061c10b805281170034005803181e202443718293005a043494c826f01e2549c3cb83ff063600740cf808e801b003417982f1001609ac1348273003609bc02082c501e20224018925f061e261c87b808b29fa510424a802705d9022e134925f042e3a5401e4031a532001403b90e5066e00dc45e85b70fce1fbc8f987c31a3e095c00784c8801b002c07892990f2e00c417a800d27f610dc019808a801b002c018868b001603c494c803105ea1e5c044801b001a209c16e808b81660332018d29901e2549c044801b04de0b14048810d0636123c10b80d70e6a00347fc82dd019a12c4018824b22de0c148ab400d82f6022a005c2c501e2) (q (ReplayFast.packedGroup 5 0xb201bc27307fd00c61628852805f0b14227402b858a103a014c2c5168d009e148802c8003000402e402384e65492010c00120e50076000907a803300048384017800241f200ac00120a9004e13982308023000483f400ba5320004002826900d2549c213828b0016049402e400b8016109a006c00504d20184034842680130184003c3390035001602f8003a532001c001800d000a004406d83bd00260b14232848d003e10ac66880088027036c1df83bd058a09ac00a912f1e9208742438587052602d401684a72b5a375c082809b05960a1a002c0030022036c0068007058a171400a80048023000c008849317110046001800d077a001c00880050796123c20383208023000c00683bd000e0b1400a85c5025a123c9b684a1238e473c031803d0a2e09c2006c00d04d6004403d803c8023000c00680db000e0b141348353017e02e418783150456008424385c4801b000c00383cb0222003401c8127091e00041628489002209c40098029080e01c2009c001058a098c04e8a612762102c281400d800e00340d940038026123c00140138006004c003800d891a0016000951b00ae13d4002824505d63f4a001c003077e004c003800d069e03cc00b807f0926148a00bd0e3058a00240da851c801b000c1de8013000e0b140068357081e38b47ff8293285e026c39a927907e6007424d400d80060efc1de8013000e0b141ab8e2d1ffe0024188800d0e6a355c93c83f307c21bcc039944f01d90036162809b0536113a004c0012a36212c8a382d10019000e0098007058a09a4001835b01e62b9ca8d825d02160022001c013000e0b141ad80f3000209a400d8007058a0c945738e2d21c63ffca8d8003098e01bc1c782b70efe2ae45be8cd911d1004e009848f0026001c00c82c5002a005a00cc013000e0b142d88017891a171200ac50505120a2c0804013802a004c00b834f007a085ca084017802600541de8007058a0d5c18a83a8802700541358007058a09a400980f306a60c3c11580010082122c0084015800e0b1408883bf002a0d3c00b875d0926221c11b401780020d3c00883bf077a005c368803d282200bc0564017858a398c9478a42802b04440038015014a000424980391716203c03681be802b04441df83bd000e0b141ab830f062a3d242e2884b0002121c203942f050e375c1e5803d0b2a0a4c1388117033a079c28b93110a062f6c3e040138cb2001a007d477089200f2006ceb9048a3f4a005d44f0082085c0114007a5320004028800705e20bdc541800d04d603e4872871b228e004c002864700160a4c01b8039000200b48a3820f0146003c4068030801f) (ReplayFast.packedGroup 3 0x62098000802b0094104400d869209dc0fa400b804a00ea004c04f0009001e0e88002800b00240e8800500c2001c0e8800a801300240e880f3000a0c0ca93802d1c1e00fc000862500520392000c1d1000a0002004c0090066074400280190016002405a804707860034135803d002a009c312801b01de02441c880410176026c00f8cc7046d00560e8803d011e0f8c01782cd09260382006c1d1001900260e8800b000a00240e8800b000a006c18180071c1e00b41c18035002e00741c78391002a154c2db825723e622ac2f0859500da06f2005c00b00a100961398024805b01a40164041858a020c016403f8ec6))) (q (ReplayFast.packedGroup 2 0x14027802b039a004c1c286b1079600c441040098002124c0039527000e383c0048841000207440078039000208740058841058e00f43e2802319ad002e003800b0bfa0744123827104a209f44019257112222dc2018673001a0dac0fb82c2801f033400e80170042004400a85950e2614cc4618837001d) (q (ReplayFast.packedGroup 1 0x1db4a938797006e0874143809b020a0b246eb4001882600040058009000a1e2c0e88003039a060a005c005001203540724009800e549c00380010012) (ReplayFast.packedGroup 0 0x2f80f10002000c003807d00c1000e0028001000e013c2268ffd2756)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33925 : (runProg 6 (evenMask 217) (s33925,get4 s33925 0) p33925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h76 h82 h84 h86 h88 h94 h98 h102 h104 h106 h108 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33925 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3539,Z7103,(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z4827,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1838,(R Z5720 u102 102),Z1838,Z1838⟩,⟨(R u63 Z2826 63),Z6402,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,Z3746,(R (R Z7239 u82 82) u94 94),Z194⟩,⟨(R Z1154 u24 24),Z5130,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2135 u97 97),(R (R Z5813 u102 102) u112 112),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3004,(R Z6682 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z414 1),Z3994,(R Z7480 u108 108),(R u1 Z414 1)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5459,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2369 u42 42),(R Z6012 u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3166 127),Z6778,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4518 u102 102),(R Z7719 u94 94),(R u79 Z659 79)⟩,⟨Z1499,Z5564,Z1499,Z1499⟩,⟨(R u113 Z2632 113),Z6159,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3274 63),Z6898,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7126 u94 94),(R u65 Z26 65)⟩,⟨(R u20 Z923 20),(R Z4859 u102 102),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1892,Z5744,Z1892,Z1892⟩,⟨(R (R Z2883 u24 24) u40 40),Z6483,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3774,(R (R Z7283 u82 82) u108 108),Z247⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5152,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z6715,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u12 Z471 12),Z4142,Z7602,(R u12 Z471 12)⟩,⟨Z1392,Z5486,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6050,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,Z6815,Z3208,Z3208⟩⟩,⟨⟨Z706,(R (R Z4606 u102 102) u112 112),(R Z7809 u108 108),Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5589 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2684,(R Z6203 u82 82),Z2684,Z2684⟩,⟨Z3327,(R Z6941 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3654,(R Z7176 u82 82),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u20 Z978 20),(R Z4898 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1945 u34 34) u40 40),Z5762,(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u49 Z2914 49),Z6588,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3832,(R Z7327 u108 108),(R Z295 u102 102)⟩,⟨Z1286,(R Z5183 u112 112),Z1286,Z1286⟩,⟨(R u12 Z2262 12),Z5872,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3087,Z6736,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z529 15),Z4358,Z7629,(R u15 Z529 15)⟩,⟨(R u12 Z1410 12),(R Z5512 u102 102),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u113 Z2529 113),Z6091,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),(R Z6836 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4714 u112 112),Z7852,(R u15 Z732 15)⟩,⟨(R Z1655 u94 94),Z5655,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2731 113),(R Z6231 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3417,Z7013,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R (R Z7216 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),Z5103,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 Z2063 104),(R Z5791 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2961,Z6628,Z2961,Z2961⟩⟩,⟨⟨Z353,Z3874,(R Z7389 u108 108),Z353⟩,⟨Z1302,Z5426,Z1302,Z1302⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨(R Z3120 u108 108),(R Z6758 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u12 Z587 12),Z4422,(R Z7678 u108 108),(R u12 Z587 12)⟩,⟨Z1453,(R Z5538 u112 112),Z1453,Z1453⟩,⟨(R u113 Z2569 113),Z6122,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),Z6871,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4805,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,Z5701,Z1791,Z1791⟩,⟨(R Z2775 u22 22),Z6272,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3464,(R Z7051 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3557,Z7110,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4845 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u98 Z1847 98),(R Z5724 u102 102),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3758,(R (R Z7244 u82 82) u94 94),(R u1 Z212 1)⟩,⟨(R u88 Z1161 88),Z5137,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z5824 u112 112),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3009,(R Z6688 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z434 65),(R Z4014 u102 102),Z7575,(R u65 Z434 65)⟩,⟨Z1363,Z5463,Z1363,Z1363⟩,⟨(R u106 Z2380 106),Z6020,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3186,Z6784,Z3186,Z3186⟩⟩,⟨⟨Z676,Z4533,(R (R Z7726 u94 94) u108 108),Z676⟩,⟨Z1506,Z5576,Z1506,Z1506⟩,⟨(R u113 Z2636 113),Z6168,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3614,Z7148,(R (R u65 Z34 65) u97 97)⟩,⟨Z936,(R Z4871 u102 102),Z936,Z936⟩,⟨Z1911,(R Z5748 u112 112),Z1911,Z1911⟩,⟨(R u88 Z2889 88),(R (R Z6514 u94 94) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z260,Z3800,(R Z7287 u82 82),Z260⟩,⟨Z1248,Z5156,Z1248,Z1248⟩,⟨(R Z2237 u108 108),Z5860,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3051 127),Z6722,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4166,Z7608,(R u106 Z495 106)⟩,⟨(R u20 Z1396 20),Z5497,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2476 u40 40),Z6068,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3217,Z6821,Z3217,Z3217⟩⟩,⟨⟨Z715,(R Z4634 u112 112),Z7816,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5606,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2695 u84 84),(R Z6212 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3345,Z6974,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R (R Z7183 u82 82) u108 108),(R u1 Z91 1)⟩,⟨(R u20 Z985 20),Z4902,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1977,(R Z5775 u112 112),Z1977,Z1977⟩,⟨(R u49 Z2926 49),Z6600,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R Z7338 u108 108),(R u15 Z308 15)⟩,⟨Z1290,(R Z5187 u112 112),Z1290,Z1290⟩,⟨Z2303,(R Z5935 u108 108),Z2303,Z2303⟩,⟨Z3095,(R Z6743 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z551 79),Z4366,(R Z7639 u94 94),(R u79 Z551 79)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5520,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u113 Z2534 113),Z6098,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3244 63),(R Z6851 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4754,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5661,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2739 113),Z6242,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3433,(R Z7028 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3706,(R (R Z7222 u82 82) u108 108),(R u20 Z147 20)⟩,⟨Z1075,Z5110,Z1075,Z1075⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5795 u102 102),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2987,Z6659,Z2987,Z2987⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3879,(R Z7412 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,Z5430,Z1306,Z1306⟩,⟨Z2347,(R Z5985 u94 94),Z2347,Z2347⟩,⟨Z3124,(R Z6762 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u12 Z591 12),Z4450,Z7682,(R u12 Z591 12)⟩,⟨Z1464,(R Z5542 u102 102),Z1464,Z1464⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6136,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u127 Z3261 127),(R Z6876 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,Z4812,Z758,Z758⟩,⟨Z1799,Z5705,Z1799,Z1799⟩,⟨(R u86 Z2783 86),Z6280,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3489,(R Z7057 u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,Z7116,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4850 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u98 Z1856 98) 104),Z5730,(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R u127 Z2852 127),Z6460,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R Z7260 u82 82) u108 108),(R u65 Z226 65)⟩,⟨Z1181,Z5142,Z1181,Z1181⟩,⟨(R u106 Z2181 106),Z5831,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R Z4034 u112 112),(R (R Z7583 u94 94) u108 108),(R u65 Z446 65)⟩,⟨Z1370,(R Z5475 u102 102),Z1370,Z1370⟩,⟨(R (R Z2398 u102 102) u112 112),Z6027,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3194,Z6790,Z3194,Z3194⟩⟩,⟨⟨Z689,Z4542,(R Z7731 u94 94),Z689⟩,⟨Z1513,Z5580,Z1513,Z1513⟩,⟨(R u20 Z2660 20),(R Z6182 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3318,(R (R Z6912 u82 82) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7164 u108 108),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z4875 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5752,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u88 Z2898 88),(R Z6532 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z271 u22 22),Z3816,(R Z7291 u82 82),(R Z271 u22 22)⟩,⟨Z1264,(R (R Z5161 u102 102) u112 112),Z1264,Z1264⟩,⟨Z2247,(R Z5864 u112 112),Z2247,Z2247⟩,⟨(R u127 Z3062 127),Z6727,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4314,Z7619,(R u106 Z505 106)⟩,⟨Z1401,(R Z5503 u112 112),Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z6079,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3226 u94 94),Z6826,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4678 u112 112),(R Z7843 u108 108),(R Z721 u94 94)⟩,⟨Z1606,(R Z5622 u102 102),Z1606,Z1606⟩,⟨(R Z2699 u84 84),(R Z6218 u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3380,Z6980,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z113,Z3677,(R Z7187 u82 82),Z113⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z5781,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6611 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3859,Z7342,(R u79 Z331 79)⟩,⟨Z1294,Z5191,Z1294,Z1294⟩,⟨Z2318,Z5957,Z2318,Z2318⟩,⟨Z3101,Z6747,Z3101,Z3101⟩⟩,⟨⟨(R Z562 u76 76),Z4378,(R Z7655 u108 108),(R Z562 u76 76)⟩,⟨Z1433,(R Z5528 u112 112),Z1433,Z1433⟩,⟨Z2541,(R Z6104 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3249 127),Z6855,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4764 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5672 u102 102),Z1765,Z1765⟩,⟨Z2750,Z6248,Z2750,Z2750⟩,⟨Z3451,Z7035,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3726,(R (R Z7227 u82 82) u94 94),(R u20 Z160 20)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5114,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2104 u42 42),(R Z5805 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2991 u42 42),Z6664,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),Z3883,(R Z7429 u108 108),(R u88 Z391 88)⟩,⟨Z1317,Z5442,Z1317,Z1317⟩,⟨Z2352,Z5996,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6767,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4466,Z7686,(R u15 Z634 15)⟩,⟨Z1490,Z5549,Z1490,Z1490⟩,⟨(R u49 Z2597 49),Z6147,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),Z6880,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4816,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u97 97),Z5711,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u86 Z2797 86),Z6290,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3496,Z7070,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7122 u94 94),(R u65 Z21 65)⟩,⟨(R u20 Z879 20),(R Z4855 u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1871,Z5740,Z1871,Z1871⟩,⟨Z2870,(R Z6475 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R Z7268 u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),Z5146,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2191,Z5835,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6707,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,Z4130,(R Z7587 u94 94),Z459⟩,⟨Z1382,(R Z5479 u102 102),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6032,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,Z6810,Z3198,Z3198⟩⟩,⟨⟨Z694,(R Z4574 u112 112),(R Z7790 u108 108),Z694⟩,⟨(R Z1522 u22 22),Z5584,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u20 Z2667 20),(R (R Z6192 u82 82) u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3323,(R Z6916 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7170,(R u65 Z62 65)⟩,⟨Z969,Z4892,Z969,Z969⟩,⟨Z1932,(R (R Z5757 u102 102) u112 112),Z1932,Z1932⟩,⟨(R u88 Z2903 88),Z6580,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z281 86),Z3828,Z7299,(R u86 Z281 86)⟩,⟨Z1273,Z5171,Z1273,Z1273⟩,⟨(R u12 Z2252 12),Z5868,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3082,(R Z6731 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4334 u102 102),(R Z7624 u108 108),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u20 Z1405 20),Z5507,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2524 49),(R Z6084 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),(R Z6831 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4694 u112 112),(R Z7847 u108 108),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),Z5650,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2712 49),(R Z6223 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3395,(R Z6991 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7194 u82 82),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),Z5099,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2009 104),(R Z5785 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),Z6619,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R Z7350 u94 94),(R u79 Z343 79)⟩,⟨Z1298,Z5421,Z1298,Z1298⟩,⟨Z2330,(R Z5962 u82 82),Z2330,Z2330⟩,⟨Z3112,(R Z6752 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u12 Z580 12),(R Z4406 u112 112),Z7665,(R u12 Z580 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5533 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2546 49),Z6111,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),Z6860,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4799,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,(R Z5678 u102 102),Z1786,Z1786⟩,⟨Z2761,Z6263,Z2761,Z2761⟩,⟨Z3456,(R (R Z7042 u82 82) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3735,(R Z7234 u82 82),(R Z190 u84 84)⟩,⟨Z1145,Z5125,Z1145,Z1145⟩,⟨(R u106 Z2110 106),(R Z5809 u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2998,(R Z6675 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u88 Z396 88),(R Z3939 u102 102),(R Z7463 u108 108),(R u88 Z396 88)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5454,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2362,Z6007,Z2362,Z2362⟩,⟨(R u127 Z3162 127),(R Z6774 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4498 u112 112),(R (R Z7707 u94 94) u108 108),(R u79 Z648 79)⟩,⟨(R Z1494 u94 94),(R Z5556 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2621 113),(R Z6152 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3270 63),(R Z6884 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4822 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨(R u63 Z2811 63),Z6316,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3522,Z7098,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,Z7104,(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4835,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1843 u40 40),(R (R Z5721 u102 102) u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u127 Z2834 127),Z6416,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3747,(R (R Z7240 u82 82) u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R Z5134 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z5814 u102 102),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u106 Z3005 106),(R Z6683 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R Z7567 u94 94),(R u1 Z415 1)⟩,⟨Z1341,(R Z5460 u112 112),Z1341,Z1341⟩,⟨(R Z2370 u42 42),Z6015,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3175,Z6780,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),(R Z4519 u102 102),(R Z7720 u94 94),(R u79 Z660 79)⟩,⟨Z1501,(R Z5573 u112 112),Z1501,Z1501⟩,⟨(R u113 Z2633 113),Z6160,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3291 127),(R Z6901 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,(R Z7127 u94 94),(R u65 Z28 65)⟩,⟨(R u20 Z924 20),(R Z4864 u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1893,Z5745,Z1893,Z1893⟩,⟨(R (R Z2884 u24 24) u40 40),Z6492,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3792,(R (R Z7284 u82 82) u108 108),Z249⟩,⟨Z1235,(R Z5153 u112 112),Z1235,Z1235⟩,⟨Z2212,(R Z5857 u112 112),Z2212,Z2212⟩,⟨(R u127 Z3045 127),Z6718,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4146,Z7604,(R Z484 u42 42)⟩,⟨Z1393,Z5487,Z1393,Z1393⟩,⟨Z2466,Z6055,Z2466,Z2466⟩,⟨Z3209,Z6816,Z3209,Z3209⟩⟩,⟨⟨Z708,(R Z4610 u102 102),(R Z7811 u108 108),Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5599 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2687,(R Z6204 u82 82),Z2687,Z2687⟩,⟨Z3331,(R Z6960 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3656,(R (R Z7177 u82 82) u94 94),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u20 Z979 20),(R Z4899 u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1946 u34 34) u40 40),Z5766,(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R u49 Z2917 49),Z6591,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z3842,Z7329,Z300⟩,⟨Z1287,Z5184,Z1287,Z1287⟩,⟨(R Z2263 u42 42),Z5890,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3091,(R Z6737 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z530 15),Z4361,Z7631,(R u15 Z530 15)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5516,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u113 Z2530 113),Z6092,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),(R Z6837 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4718 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6232 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3418,(R Z7022 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R Z7218 u82 82),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z5104,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R Z5792 u102 102) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2965,(R Z6654 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z374 u24 24),Z3875,Z7392,(R Z374 u24 24)⟩,⟨Z1303,(R Z5427 u112 112),Z1303,Z1303⟩,⟨Z2343,Z5972,Z2343,Z2343⟩,⟨(R Z3121 u108 108),(R (R Z6759 u82 82) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u12 Z588 12),Z4426,(R Z7679 u108 108),(R u12 Z588 12)⟩,⟨Z1454,Z5539,Z1454,Z1454⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6123,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u127 Z3258 127),Z6872,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4809 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,(R Z5702 u112 112),Z1796,Z1796⟩,⟨(R Z2776 u22 22),(R Z6274 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3465,(R Z7052 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R Z7113 u108 108),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4846,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u98 Z1848 98),Z5726,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2847 127),Z6444,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R (R Z7245 u82 82) u94 94),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),Z5138,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2172 106),Z5826,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3010 106),Z6691,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4018,Z7576,(R u65 Z437 65)⟩,⟨Z1364,(R Z5464 u102 102),Z1364,Z1364⟩,⟨(R u106 Z2381 106),Z6023,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3190,Z6785,Z3190,Z3190⟩⟩,⟨⟨Z682,Z4534,(R Z7727 u94 94),Z682⟩,⟨Z1507,(R Z5577 u112 112),Z1507,Z1507⟩,⟨Z2645,(R Z6170 u82 82),Z2645,Z2645⟩,⟨(R u127 Z3297 127),(R Z6908 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7149,Z35⟩,⟨Z960,(R (R Z4872 u102 102) u112 112),Z960,Z960⟩,⟨Z1912,(R Z5749 u112 112),Z1912,Z1912⟩,⟨(R u88 Z2892 88),(R Z6519 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z262,Z3810,(R Z7288 u82 82),Z262⟩,⟨Z1259,(R Z5157 u102 102),Z1259,Z1259⟩,⟨(R Z2238 u108 108),Z5861,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),Z6723,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,(R Z4174 u112 112),Z7609,Z502⟩,⟨(R u12 Z1397 12),Z5498,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2477,Z6071,Z2477,Z2477⟩,⟨Z3220,Z6823,Z3220,Z3220⟩⟩,⟨⟨(R Z718 u94 94),Z4637,(R Z7834 u108 108),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5607,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2696 u84 84),(R (R Z6214 u82 82) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3372,(R Z6977 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R Z7184 u82 82),(R u1 Z92 1)⟩,⟨(R u20 Z986 20),Z5088,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1989,Z5777,Z1989,Z1989⟩,⟨(R u49 Z2927 49),Z6607,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3849,Z7339,(R u15 Z309 15)⟩,⟨Z1291,(R Z5188 u112 112),Z1291,Z1291⟩,⟨Z2304,Z5954,Z2304,Z2304⟩,⟨Z3096,Z6744,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z555 79),Z4370,(R Z7640 u94 94),(R u79 Z555 79)⟩,⟨Z1421,Z5521,Z1421,Z1421⟩,⟨(R u113 Z2536 113),Z6100,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3245 63),Z6852,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4756,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5662,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2743 113),Z6243,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3434,(R Z7030 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3716,(R Z7223 u82 82),(R u20 Z151 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5111 u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5802 u102 102),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R Z2988 u42 42),Z6660,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3880,Z7415,(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R Z5434 u102 102),Z1307,Z1307⟩,⟨Z2348,(R Z5986 u94 94),Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R Z6763 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R Z4454 u112 112),Z7683,Z618⟩,⟨Z1465,Z5545,Z1465,Z1465⟩,⟨Z2594,Z6139,Z2594,Z2594⟩,⟨(R u127 Z3263 127),(R Z6877 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4813,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1800,Z5706,Z1800,Z1800⟩,⟨(R u86 Z2788 86),Z6282,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3491,Z7060,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7117,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4851,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5731,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨Z2855,Z6470,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7262 u82 82),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5143,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z5832 u112 112),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u63 Z3019 63),Z6703,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4038,(R Z7584 u94 94),(R u65 Z449 65)⟩,⟨Z1371,(R Z5476 u102 102),Z1371,Z1371⟩,⟨Z2401,Z6028,Z2401,Z2401⟩,⟨Z3195,Z6791,Z3195,Z3195⟩⟩,⟨⟨Z690,Z4546,Z7773,Z690⟩,⟨Z1516,(R Z5581 u112 112),Z1516,Z1516⟩,⟨Z2664,(R Z6186 u82 82),Z2664,Z2664⟩,⟨Z3320,(R Z6913 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z7166 u108 108),(R u1 Z40 1)⟩,⟨(R Z965 u84 84),Z4880,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z5753 u102 102),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u104 Z2899 104),Z6571,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z272 u22 22),Z3817,(R Z7292 u82 82),(R Z272 u22 22)⟩,⟨Z1265,(R Z5162 u102 102),Z1265,Z1265⟩,⟨Z2248,(R Z5865 u112 112),Z2248,Z2248⟩,⟨(R u127 Z3063 127),Z6728,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4318,Z7620,(R Z506 u76 76)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5504 u112 112),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u49 Z2511 49),Z6080,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u94 94),Z6827,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),Z4682,(R Z7844 u108 108),(R Z722 u94 94)⟩,⟨(R Z1627 u24 24),(R Z5623 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R Z6219 u82 82),Z2700,Z2700⟩,⟨Z3392,Z6981,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R Z7189 u82 82),(R u65 Z115 65)⟩,⟨Z1037,(R Z5093 u102 102),Z1037,Z1037⟩,⟨(R u104 Z2004 104),Z5782,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2940 113),(R Z6612 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R Z7345 u94 94),(R u79 Z335 79)⟩,⟨Z1295,Z5192,Z1295,Z1295⟩,⟨Z2319,Z5958,Z2319,Z2319⟩,⟨Z3106,(R Z6748 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z569 12),Z4379,(R Z7662 u108 108),(R u12 Z569 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5529,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2542 49),Z6106,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),Z6857,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4765,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R Z5674 u102 102),Z1770,Z1770⟩,⟨Z2753,(R Z6250 u94 94),Z2753,Z2753⟩,⟨Z3452,(R Z7037 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3727,(R Z7229 u82 82),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1129,Z5115,Z1129,Z1129⟩,⟨(R Z2105 u42 42),(R Z5806 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2992,Z6668,Z2992,Z2992⟩⟩,⟨⟨(R u104 Z392 104),Z3884,(R Z7436 u94 94),(R u104 Z392 104)⟩,⟨Z1318,Z5443,Z1318,Z1318⟩,⟨Z2356,Z5999,Z2356,Z2356⟩,⟨(R u127 Z3152 127),(R Z6768 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4470,Z7687,(R u79 Z645 79)⟩,⟨Z1491,(R Z5553 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2598 49),Z6148,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),Z6881,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4817 u102 102),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1814 u97 97),Z5712,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2800 u102 102),Z6291,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3508,Z7074,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7123 u94 94) u108 108),(R u65 Z22 65)⟩,⟨(R Z889 u22 22),Z4856,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1873,Z5741,Z1873,Z1873⟩,⟨(R Z2880 u40 40),(R Z6476 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,(R Z7269 u82 82),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5147,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2197,Z5836,Z2197,Z2197⟩,⟨(R u63 Z3031 63),Z6712,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u12 Z460 12),Z4131,Z7599,(R u12 Z460 12)⟩,⟨Z1388,(R Z5480 u102 102),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,Z6812,Z3199,Z3199⟩⟩,⟨⟨Z695,Z4582,Z7791,Z695⟩,⟨(R Z1525 u22 22),Z5585,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2668,(R Z6198 u82 82),Z2668,Z2668⟩,⟨Z3324,(R Z6921 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z7171,(R u65 Z63 65)⟩,⟨(R u20 Z972 20),(R Z4894 u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1933,(R Z5758 u102 102),Z1933,Z1933⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6583 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z284,Z3829,Z7304,Z284⟩,⟨Z1282,Z5178,Z1282,Z1282⟩,⟨Z2259,(R Z5869 u112 112),Z2259,Z2259⟩,⟨Z3083,Z6732,Z3083,Z3083⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4346,(R Z7626 u108 108),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1406 12),Z5508,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u113 Z2525 113),Z6087,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R Z6833 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4698,(R Z7848 u108 108),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),Z5651,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2717 49),(R Z6227 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3397,(R Z7004 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R (R Z7197 u82 82) u108 108),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z5100,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2010 104),Z5787,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2955 113),Z6620,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R Z7351 u94 94),(R u79 Z344 79)⟩,⟨Z1299,(R Z5422 u102 102),Z1299,Z1299⟩,⟨Z2331,(R Z5963 u82 82),Z2331,Z2331⟩,⟨Z3115,(R (R Z6753 u82 82) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z581 12),(R Z4407 u112 112),Z7666,(R u12 Z581 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5534,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2548 49),Z6112,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3254 127),Z6861,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4800,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1787,(R Z5679 u102 102),Z1787,Z1787⟩,⟨Z2765,Z6264,Z2765,Z2765⟩,⟨Z3458,(R Z7044 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3739,(R Z7235 u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),Z5127,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2112 106),(R Z5810 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3001 106),(R Z6676 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z3959 u112 112),Z7465,(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5455 u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2363,Z6008,Z2363,Z2363⟩,⟨(R u127 Z3163 127),Z6775,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R Z7709 u94 94),(R u79 Z656 79)⟩,⟨(R Z1495 u94 94),(R Z5557 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2622 113),Z6155,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3271 63),Z6889,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4823,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1826,Z5716,Z1826,Z1826⟩,⟨(R u63 Z2814 63),Z6319,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3524,Z7099,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,Z7106,(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4838,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1844 u34 34) u40 40),(R Z5722 u102 102),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u127 Z2837 127),(R Z6430 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3749,(R (R Z7242 u82 82) u94 94),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),Z5135,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2168 106),(R Z5815 u102 102),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3007 106),(R Z6684 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4002,Z7570,(R u1 Z424 1)⟩,⟨Z1345,Z5461,Z1345,Z1345⟩,⟨(R Z2371 u42 42),Z6016,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3177,Z6781,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4522,(R (R Z7723 u94 94) u108 108),Z669⟩,⟨Z1503,Z5574,Z1503,Z1503⟩,⟨(R u113 Z2634 113),Z6163,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3292 127),(R Z6904 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3604,Z7142,(R u65 Z29 65)⟩,⟨Z934,Z4867,Z934,Z934⟩,⟨Z1894,Z5746,Z1894,Z1894⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6500 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z251,Z3793,(R (R Z7285 u82 82) u108 108),Z251⟩,⟨Z1236,Z5154,Z1236,Z1236⟩,⟨Z2214,(R Z5858 u112 112),Z2214,Z2214⟩,⟨(R u127 Z3049 127),Z6719,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z491,Z4147,Z7606,Z491⟩,⟨Z1394,(R Z5495 u112 112),Z1394,Z1394⟩,⟨Z2467,Z6066,Z2467,Z2467⟩,⟨Z3211,Z6817,Z3211,Z3211⟩⟩,⟨⟨Z710,(R Z4614 u102 102),Z7812,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5603,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2690,(R Z6210 u82 82),Z2690,Z2690⟩,⟨Z3335,(R Z6966 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z7180 u82 82),Z88⟩,⟨(R u20 Z980 20),(R Z4900 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1948 u40 40),Z5767,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2920 49),Z6595,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3845,Z7331,(R u15 Z302 15)⟩,⟨Z1288,Z5185,Z1288,Z1288⟩,⟨Z2295,Z5891,Z2295,Z2295⟩,⟨Z3093,Z6739,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),Z4362,(R Z7635 u94 94),(R u15 Z531 15)⟩,⟨(R u20 Z1412 20),(R Z5517 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2531 113),Z6095,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z6838 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4722,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5659 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),Z6234,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3420,Z7024,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3703,(R Z7219 u82 82),Z139⟩,⟨(R u86 Z1058 86),Z5105,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5793 u102 102),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2978,(R Z6655 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3876,Z7395,(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,Z5428,Z1304,Z1304⟩,⟨Z2344,Z5978,Z2344,Z2344⟩,⟨(R Z3122 u108 108),(R Z6760 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4434 u102 102),(R Z7680 u108 108),(R u12 Z589 12)⟩,⟨Z1455,Z5540,Z1455,Z1455⟩,⟨(R u113 Z2572 113),(R Z6128 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),(R Z6874 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4810,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,(R Z5703 u112 112),Z1797,Z1797⟩,⟨(R Z2778 u22 22),(R Z6276 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3467,Z7055,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z7114,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4848,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1850 104),(R Z5728 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2849 127),(R Z6451 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R Z7246 u82 82) u94 94),(R u65 Z221 65)⟩,⟨Z1167,(R Z5139 u102 102),Z1167,Z1167⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5827,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u106 Z3011 106),Z6692,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4026,Z7577,(R u65 Z440 65)⟩,⟨Z1366,(R Z5469 u112 112),Z1366,Z1366⟩,⟨Z2384,Z6024,Z2384,Z2384⟩,⟨Z3192,(R Z6788 u108 108),Z3192,Z3192⟩⟩,⟨⟨Z685,Z4535,(R Z7729 u94 94),Z685⟩,⟨Z1510,Z5578,Z1510,Z1510⟩,⟨Z2647,(R Z6172 u82 82),Z2647,Z2647⟩,⟨(R Z3316 u112 112),(R Z6909 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7160,(R u1 Z36 1)⟩,⟨Z961,(R Z4873 u102 102),Z961,Z961⟩,⟨Z1917,Z5750,Z1917,Z1917⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6520 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z268 u22 22),Z3813,(R Z7289 u82 82),(R Z268 u22 22)⟩,⟨Z1260,(R Z5159 u102 102),Z1260,Z1260⟩,⟨(R Z2240 u108 108),Z5862,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3057 127),Z6725,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4178,Z7611,(R u106 Z503 106)⟩,⟨(R u20 Z1399 20),Z5501,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2478 u40 40),Z6072,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3224,(R Z6824 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z719,Z4639,Z7837,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5620 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2697 u84 84),(R (R Z6215 u82 82) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3375,Z6978,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R Z7185 u82 82),(R u1 Z101 1)⟩,⟨(R u20 Z990 20),Z5089,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1990,Z5778,Z1990,Z1990⟩,⟨(R u49 Z2929 49),Z6608,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3854,Z7340,(R u15 Z317 15)⟩,⟨Z1292,(R Z5189 u112 112),Z1292,Z1292⟩,⟨Z2313,Z5955,Z2313,Z2313⟩,⟨Z3097,Z6745,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z556 79),Z4374,(R Z7641 u94 94),(R u79 Z556 79)⟩,⟨Z1424,Z5522,Z1424,Z1424⟩,⟨(R u113 Z2538 113),(R Z6102 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),Z6853,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4757,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z5663 u102 102),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u113 Z2744 113),Z6244,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3436,Z7031,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3719,(R Z7224 u82 82),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5112,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2083,(R (R Z5803 u102 102) u112 112),Z2083,Z2083⟩,⟨(R Z2989 u42 42),Z6662,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z382 88),Z3881,(R Z7423 u94 94),(R u88 Z382 88)⟩,⟨Z1308,(R Z5439 u112 112),Z1308,Z1308⟩,⟨Z2350,(R Z5987 u94 94),Z2350,Z2350⟩,⟨(R u63 Z3128 63),Z6764,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4458,Z7684,(R u15 Z621 15)⟩,⟨Z1470,(R Z5547 u112 112),Z1470,Z1470⟩,⟨(R u49 Z2595 49),Z6140,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3264,Z6878,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),Z4814,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,Z5707,Z1808,Z1808⟩,⟨(R u86 Z2792 86),Z6286,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3493,Z7065,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7119 u94 94),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4853,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u98 Z1860 98),Z5738,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2859,(R Z6473 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7264 u82 82),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5144 u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5833 u112 112),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3023 63),Z6704,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4042,(R Z7585 u94 94),(R u65 Z452 65)⟩,⟨Z1375,(R (R Z5477 u102 102) u112 112),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6030,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,(R Z6807 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z691,Z4550,Z7784,Z691⟩,⟨Z1519,(R Z5582 u112 112),Z1519,Z1519⟩,⟨(R u20 Z2665 20),(R Z6187 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3321,(R Z6914 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7167,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4890 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5755 u102 102),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u88 Z2900 88),Z6572,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z273 u22 22),Z3823,Z7294,(R Z273 u22 22)⟩,⟨Z1267,(R Z5163 u102 102),Z1267,Z1267⟩,⟨(R u12 Z2249 12),Z5866,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3068,Z6729,Z3068,Z3068⟩⟩,⟨⟨Z512,Z4322,Z7622,Z512⟩,⟨(R u20 Z1403 20),(R Z5505 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2515 49),(R Z6082 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3228 u94 94),Z6828,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4686,(R Z7845 u108 108),(R Z723 u94 94)⟩,⟨(R Z1628 u24 24),(R Z5624 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6220 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3393,(R (R Z6987 u94 94) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R Z7190 u82 82),(R u65 Z116 65)⟩,⟨Z1038,Z5094,Z1038,Z1038⟩,⟨(R u104 Z2006 104),(R Z5783 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2943 113),Z6615,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R Z7347 u94 94),(R u79 Z340 79)⟩,⟨Z1296,Z5418,Z1296,Z1296⟩,⟨Z2326,Z5959,Z2326,Z2326⟩,⟨Z3108,(R Z6749 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u12 Z576 12),(R Z4386 u102 102),Z7663,(R u12 Z576 12)⟩,⟨(R Z1442 u84 84),Z5531,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2543 49),Z6107,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),(R Z6858 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4766,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R (R Z5676 u102 102) u112 112),Z1783,Z1783⟩,⟨Z2755,Z6260,Z2755,Z2755⟩,⟨Z3454,(R Z7040 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3729,(R Z7230 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨(R Z2107 u42 42),(R (R Z5807 u102 102) u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2994 106),Z6672,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z393 88),Z3885,(R Z7441 u94 94),(R u88 Z393 88)⟩,⟨Z1324,(R Z5445 u102 102),Z1324,Z1324⟩,⟨Z2357,Z6000,Z2357,Z2357⟩,⟨(R u127 Z3153 127),Z6770,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4478 u102 102),(R Z7701 u94 94),(R u79 Z646 79)⟩,⟨Z1492,(R Z5554 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2610 49),(R Z6150 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3268 63),Z6882,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4820,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1815 u97 97),(R Z5713 u112 112),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2806,Z6292,Z2806,Z2806⟩,⟨Z3517,Z7095,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R Z7124 u94 94),(R u65 Z24 65)⟩,⟨Z917,Z4857,Z917,Z917⟩,⟨Z1879,Z5742,Z1879,Z1879⟩,⟨(R Z2881 u24 24),Z6479,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R Z7271 u82 82),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5148 u102 102),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2198,(R Z5853 u112 112),Z2198,Z2198⟩,⟨(R u63 Z3035 63),Z6713,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u12 Z462 12),Z4134,(R Z7600 u108 108),(R u12 Z462 12)⟩,⟨Z1389,(R Z5484 u112 112),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6038,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,(R Z6813 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z702,(R Z4598 u102 102),Z7795,Z702⟩,⟨(R Z1526 u22 22),Z5586,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2678,(R Z6199 u82 82),Z2678,Z2678⟩,⟨Z3325,Z6929,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3649,(R Z7173 u82 82),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u20 Z973 20),Z4895,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1934,(R Z5759 u102 102),Z1934,Z1934⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6584 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u86 Z287 86),Z3830,(R Z7321 u94 94),(R u86 Z287 86)⟩,⟨Z1283,(R Z5179 u112 112),Z1283,Z1283⟩,⟨(R u12 Z2260 12),(R Z5870 u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3085,Z6733,Z3085,Z3085⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4350,Z7627,(R u15 (R u12 Z519 12) 15)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5509,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u113 Z2526 113),Z6088,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R (R Z6834 u94 94) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4702,Z7849,(R u15 Z730 15)⟩,⟨(R u88 Z1649 88),Z5653,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2719 49),(R Z6228 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3399,Z7006,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7199 u82 82),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z5101,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,Z5788,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6623,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R Z7352 u94 94),(R u79 Z346 79)⟩,⟨Z1300,Z5423,Z1300,Z1300⟩,⟨Z2339,(R Z5964 u82 82),Z2339,Z2339⟩,⟨(R Z3118 u108 108),(R Z6755 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u12 Z585 12),Z4410,(R Z7673 u108 108),(R u12 Z585 12)⟩,⟨Z1447,Z5536,Z1447,Z1447⟩,⟨(R u49 Z2550 49),Z6119,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3255 127),Z6862,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4802,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,Z5686,Z1788,Z1788⟩,⟨Z2767,Z6270,Z2767,Z2767⟩,⟨Z3460,(R (R Z7048 u82 82) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3742,(R Z7236 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),Z5128,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z5811 u102 102) u112 112),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3002,(R Z6679 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3978,Z7467,(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1338 u82 82),Z5456,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2364,(R Z6009 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6776,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4506,(R Z7711 u94 94),(R u79 Z657 79)⟩,⟨(R Z1496 u94 94),(R Z5558 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2623 113),Z6156,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3272 63),(R Z6890 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4824,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1827,(R Z5717 u102 102),Z1827,Z1827⟩,⟨(R u63 Z2815 63),(R Z6330 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3525,Z7101,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3553,(R Z7107 u94 94),(R u1 Z6 1)⟩,⟨Z811,(R Z4840 u102 102),Z811,Z811⟩,⟨(R u104 (R u98 Z1845 98) 104),(R Z5723 u102 102),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R u127 Z2840 127),(R Z6432 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),Z5136,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z5816 u102 102),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u106 Z3008 106),(R Z6686 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4006,(R Z7573 u108 108),(R u1 Z426 1)⟩,⟨Z1362,Z5462,Z1362,Z1362⟩,⟨Z2372,Z6019,Z2372,Z2372⟩,⟨Z3182,(R Z6782 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z671,Z4530,(R (R Z7724 u94 94) u108 108),Z671⟩,⟨Z1504,Z5575,Z1504,Z1504⟩,⟨(R u113 Z2635 113),Z6164,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3294 127),(R Z6905 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7144,(R u65 Z31 65)⟩,⟨Z935,(R Z4870 u102 102),Z935,Z935⟩,⟨Z1896,(R Z5747 u112 112),Z1896,Z1896⟩,⟨Z2886,(R Z6503 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z256,Z3794,(R (R Z7286 u82 82) u108 108),Z256⟩,⟨Z1247,Z5155,Z1247,Z1247⟩,⟨(R Z2236 u108 108),(R Z5859 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3050 127),(R Z6720 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4154 u102 102),(R Z7607 u108 108),(R u106 Z492 106)⟩,⟨Z1395,Z5496,Z1395,Z1395⟩,⟨(R Z2475 u40 40),Z6067,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3214,(R Z6818 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z712,(R Z4618 u102 102),Z7815,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5605,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2694,(R Z6211 u82 82),Z2694,Z2694⟩,⟨Z3341,(R Z6971 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R Z7182 u82 82),(R u1 Z89 1)⟩,⟨(R u20 Z984 20),Z4901,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1950 u34 34) u40 40),Z5774,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u49 Z2921 49),Z6596,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3847,(R Z7332 u94 94),(R u15 Z305 15)⟩,⟨Z1289,Z5186,Z1289,Z1289⟩,⟨Z2300,(R Z5934 u108 108),Z2300,Z2300⟩,⟨Z3094,Z6740,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z550 79),Z4363,(R (R Z7638 u94 94) u108 108),(R u79 Z550 79)⟩,⟨(R u12 Z1413 12),Z5518,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2533 113),Z6096,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3242 63),Z6848,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4726,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z6236,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3432,(R Z7027 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3704,(R Z7221 u82 82),Z141⟩,⟨(R u86 Z1059 86),(R Z5106 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5794 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2986 u42 42),(R Z6656 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3878,Z7396,(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,Z5429,Z1305,Z1305⟩,⟨Z2345,Z5982,Z2345,Z2345⟩,⟨(R Z3123 u108 108),(R Z6761 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u12 Z590 12),Z4438,(R Z7681 u108 108),(R u12 Z590 12)⟩,⟨Z1456,Z5541,Z1456,Z1456⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6135,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u127 Z3260 127),(R Z6875 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4811,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,(R Z5704 u112 112),Z1798,Z1798⟩,⟨Z2781,Z6278,Z2781,Z2781⟩,⟨Z3488,Z7056,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7115,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4849,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1851 104),Z5729,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2850 127),Z6458,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R (R Z7247 u82 82) u94 94),(R u65 Z225 65)⟩,⟨Z1168,Z5140,Z1168,Z1168⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z5828 u112 112),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3013,Z6695,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z441 65),Z4030,(R Z7580 u94 94),(R u65 Z441 65)⟩,⟨Z1369,(R Z5473 u102 102),Z1369,Z1369⟩,⟨(R u106 Z2393 106),Z6026,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3193,Z6789,Z3193,Z3193⟩⟩,⟨⟨Z688,(R Z4538 u112 112),(R Z7730 u94 94),Z688⟩,⟨Z1512,Z5579,Z1512,Z1512⟩,⟨(R u20 Z2654 20),(R Z6176 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3317,(R Z6911 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R Z7163 u108 108),(R u1 Z37 1)⟩,⟨Z963,(R Z4874 u102 102),Z963,Z963⟩,⟨(R (R Z1918 u97 97) u102 102),Z5751,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u104 Z2897 104),(R Z6523 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z270 u22 22),Z3814,(R Z7290 u82 82),(R Z270 u22 22)⟩,⟨Z1262,(R Z5160 u102 102),Z1262,Z1262⟩,⟨Z2241,(R Z5863 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6726 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4182,(R Z7618 u108 108),(R u106 Z504 106)⟩,⟨(R u12 Z1400 12),Z5502,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2479 u40 40),Z6078,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3225 u94 94),Z6825,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),Z4674,Z7840,(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5621 u102 102) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2698 u84 84),(R (R Z6216 u82 82) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3378,Z6979,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R Z7186 u82 82),(R u1 Z104 1)⟩,⟨(R (R u20 Z991 20) u24 24),Z5090,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z2001 u40 40),(R Z5779 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6610 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3858,Z7341,(R u15 Z320 15)⟩,⟨Z1293,Z5190,Z1293,Z1293⟩,⟨Z2317,Z5956,Z2317,Z2317⟩,⟨Z3099,Z6746,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),Z4377,(R Z7642 u94 94),(R u79 Z557 79)⟩,⟨Z1427,(R Z5523 u102 102),Z1427,Z1427⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6103 u82 82),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3248 127),Z6854,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4759 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5671,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u113 Z2745 113),Z6246,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3437,Z7034,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3725,(R Z7226 u82 82),(R u12 Z159 12)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5113,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2096,(R Z5804 u102 102),Z2096,Z2096⟩,⟨(R Z2990 u42 42),Z6663,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3882,Z7426,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1311,Z5441,Z1311,Z1311⟩,⟨Z2351,Z5995,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6766,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4462,Z7685,(R u15 Z622 15)⟩,⟨Z1471,Z5548,Z1471,Z1471⟩,⟨(R u49 Z2596 49),Z6146,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3265 63),Z6879,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4815,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u97 97),(R Z5708 u102 102),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u86 Z2794 86),Z6288,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3495,Z7067,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7120 u94 94),(R u65 Z20 65)⟩,⟨(R u20 Z878 20),Z4854,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u104 Z1863 104),(R Z5739 u112 112),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2860,(R Z6474 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R (R Z7267 u82 82) u108 108),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5145,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2189,(R Z5834 u112 112),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6706,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z4046,(R Z7586 u94 94),Z455⟩,⟨Z1376,(R Z5478 u102 102),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6031,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,Z6809,Z3197,Z3197⟩⟩,⟨⟨Z693,(R Z4554 u102 102),(R Z7788 u108 108),Z693⟩,⟨(R Z1521 u22 22),(R Z5583 u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u20 Z2666 20),(R (R Z6190 u82 82) u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3322,(R Z6915 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z7168,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4891,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u97 97),(R Z5756 u102 102),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6579,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z275,Z3826,(R Z7296 u94 94),Z275⟩,⟨Z1268,(R Z5164 u102 102),Z1268,Z1268⟩,⟨(R u12 Z2251 12),Z5867,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3071,Z6730,Z3071,Z3071⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4326,(R Z7623 u108 108),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1404 12),Z5506,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2518 49),(R Z6083 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3229 u94 94),(R Z6830 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4690,(R Z7846 u108 108),(R u15 Z726 15)⟩,⟨Z1629,(R Z5647 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6222 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3394,(R Z6989 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R (R Z7191 u82 82) u94 94),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),(R Z5098 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2007 104),(R Z5784 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2947 113),Z6616,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R Z7349 u94 94),(R u79 Z341 79)⟩,⟨Z1297,Z5420,Z1297,Z1297⟩,⟨Z2329,Z5960,Z2329,Z2329⟩,⟨Z3110,(R Z6751 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u12 Z579 12),(R Z4405 u112 112),Z7664,(R u12 Z579 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5532,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2545 49),Z6108,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3252 127),Z6859,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4767,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1785,(R Z5677 u102 102),Z1785,Z1785⟩,⟨Z2756,Z6262,Z2756,Z2756⟩,⟨Z3455,(R Z7041 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3733,(R (R Z7233 u82 82) u108 108),(R Z189 u76 76)⟩,⟨Z1142,(R Z5118 u102 102),Z1142,Z1142⟩,⟨(R Z2108 u42 42),(R Z5808 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6674 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3886,(R Z7443 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1330,(R Z5450 u112 112),Z1330,Z1330⟩,⟨Z2358,Z6006,Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6773,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4490,(R Z7702 u94 94),(R u79 Z647 79)⟩,⟨Z1493,(R (R Z5555 u102 102) u112 112),Z1493,Z1493⟩,⟨Z2619,(R Z6151 u108 108),Z2619,Z2619⟩,⟨(R u63 Z3269 63),Z6883,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4821,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1817 u97 97),Z5714,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2808 63),Z6303,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3521,(R Z7096 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7125 u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z922 20),Z4858,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1880,(R Z5743 u112 112),Z1880,Z1880⟩,⟨(R (R Z2882 u24 24) u40 40),Z6482,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z3773,(R (R Z7278 u82 82) u108 108),Z244⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5151,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2203,Z5855,Z2203,Z2203⟩,⟨(R u63 Z3036 63),(R Z6714 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u12 Z470 12),Z4138,Z7601,(R u12 Z470 12)⟩,⟨Z1390,Z5485,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6040,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,Z6814,Z3201,Z3201⟩⟩,⟨⟨Z704,(R Z4601 u102 102),Z7805,Z704⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨Z2681,(R Z6200 u82 82),Z2681,Z2681⟩,⟨Z3326,(R Z6935 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R Z7175 u82 82),(R u65 Z66 65)⟩,⟨(R u20 Z974 20),Z4897,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1944,(R Z5760 u102 102),Z1944,Z1944⟩,⟨Z2912,Z6587,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z290 86),Z3831,Z7324,(R u86 Z290 86)⟩,⟨Z1285,Z5181,Z1285,Z1285⟩,⟨(R u12 Z2261 12),(R Z5871 u112 112),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3086,Z6735,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),(R Z4354 u112 112),Z7628,(R u15 Z524 15)⟩,⟨(R u20 Z1409 20),Z5510,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2527 113),Z6089,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),(R Z6835 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4710 u112 112),Z7850,(R u15 Z731 15)⟩,⟨(R u88 Z1650 88),(R Z5654 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2727 113),(R Z6230 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3412,(R Z7011 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R Z7215 u82 82),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z5102,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 Z2062 104),(R Z5790 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2958 113),Z6624,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z3873,Z7371,Z349⟩,⟨Z1301,Z5425,Z1301,Z1301⟩,⟨Z2341,Z5966,Z2341,Z2341⟩,⟨Z3119,(R Z6756 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u12 Z586 12),Z4419,Z7676,(R u12 Z586 12)⟩,⟨Z1452,Z5537,Z1452,Z1452⟩,⟨(R u113 Z2568 113),Z6120,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),Z6870,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4804 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R Z5694 u112 112),Z1789,Z1789⟩,⟨Z2774,Z6271,Z2774,Z2774⟩,⟨Z3463,(R Z7050 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3745,(R Z7237 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R Z5129 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z5812 u102 102) u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3003 106),(R Z6680 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z406,Z3990,(R Z7479 u108 108),Z406⟩,⟨(R (R Z1339 u82 82) u94 94),Z5458,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2368,(R Z6011 u108 108),Z2368,Z2368⟩,⟨(R u127 Z3165 127),Z6777,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4517 u102 102),(R (R Z7718 u94 94) u108 108),(R u79 Z658 79)⟩,⟨(R Z1497 u94 94),(R Z5562 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2624 113),Z6158,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3273 63),(R Z6896 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4825,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R Z5719 u102 102),Z1828,Z1828⟩,⟨(R u63 Z2824 63),(R Z6332 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3536,(R Z7102 u108 108),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33925 ok33925)
