import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s18167 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080980466318344208) (lf 155653) (lf 155653)) (node (lf 91277957943849737030778894) (lf 76969572335628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 16980386013) (lf 3195173)) (node (node (lf 13892968591) (lf 8043735284817523802176) (lf 13892968591) (lf 13892968591)) (node (lf 1405189058262908968) (lf 1044928579017981988) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 15638257831) (lf 3473761)) (node (node (lf 14698111115) (lf 105013293023252) (lf 14698111115) (lf 14698111115)) (node (lf 6778691653) (lf 8117450201319434911804) (lf 6778691653) (lf 6778691653)) (lf 16309182643) (lf 981891931620196380)) (node (node (lf 88859811084653856798556166) (lf 115461539381304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734814781461) (lf 114852675792889672658419772) (lf 981897981551394894))) (node (node (node (lf 1089541) (lf 8265006121918684200988) (lf 1089541) (lf 1089541)) (node (lf 7583834159) (lf 846753703007846412) (lf 7583834159) (lf 7583834159)) (lf 1585320401457348640) (lf 3522871)) (node (node (lf 1220629) (lf 8265123246295321624660) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 909834881834975268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 132506789404841) (lf 3342709)) (node (node (lf 121506572181645) (lf 105014769303588) (lf 121506572181645) (lf 121506572181645)) (node (lf 180326886850568) (lf 945863681135755332) (lf 180326886850568) (lf 180326886850568)) (lf 16712114405) (lf 1135014319756378152)) (node (node (lf 2751782921) (lf 122608700719172) (lf 2751782921) (lf 2751782921)) (lf 12618104422856248672326) (lf 2105595) (lf 1135026965952036954))) (node (node (node (lf 11208302727) (lf 7822284270745919422504) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 81371108507668) (lf 12282388627) (lf 12282388627)) (lf 1925351) (lf 3178821)) (node (node (lf 117108525670533) (lf 1004411577682149384) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091067) (lf 882796790993584166) (lf 16980091067) (lf 16980091067)) (lf 8389533805) (lf 3408255)) (node (node (lf 1564833) (lf 14966161444) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 1098989367538319434) (lf 1695823) (lf 1695823)) (lf 66528440393785) (lf 1080971124630487086)) (node (node (lf 3959808043) (lf 120959097733212) (lf 3959808043) (lf 3959808043)) (lf 136354475983060) (lf 8658067553) (lf 819750793317302288))) (node (node (node (lf 11476770955) (lf 9298023799943902789678) (lf 11476770955) (lf 11476770955)) (node (lf 16376103060) (lf 891794097328144404) (lf 16376103060) (lf 16376103060)) (lf 7315693637) (lf 3277139)) (node (node (lf 10805747849) (lf 882810539720867852) (lf 10805747849) (lf 10805747849)) (node (lf 4362575929) (lf 891820483057057848) (lf 4362575929) (lf 4362575929)) (lf 7584194665) (lf 117660831105040)) (node (node (lf 6510092321) (lf 105014769844266) (lf 6510092321) (lf 6510092321)) (lf 102158438002440724053245970) (lf 16980599027) (lf 963877535123947578)) (node (node (lf 7315218469) (lf 765686710691774472) (lf 7315218469) (lf 7315218469)) (lf 53332555816989) (lf 3219847) (lf 1080963973643681808)))) (node (node (node (node (lf 1204357) (lf 1117012562409111568) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 945832893064970252) (lf 855780147877691534) (lf 855780147877691534)) (lf 16980353181) (lf 3162407)) (node (node (lf 1204243) (lf 9298113881832055013440) (lf 1204243) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 108856349229092) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16577781927) (lf 3162467)) (node (node (lf 51129237020685) (lf 891817739512496148) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 945859283089244220) (lf 1630279) (lf 1630279)) (lf 68727597867109) (lf 1135014318951071772)) (node (node (lf 127005338443943) (lf 134153237332024) (lf 127005338443943) (lf 127005338443943)) (lf 64327672045589) (lf 141304224522429) (lf 963886881576763476))) (node (node (node (lf 2483200005) (lf 8265096193911231774748) (lf 2483200005) (lf 2483200005)) (node (lf 925737) (lf 8560280119092047478796) (lf 925737) (lf 925737)) (lf 1843361) (lf 3309881)) (node (node (lf 10182981046450943836164) (lf 9150666041026793046100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 107759387836452) (lf 35738222026781) (lf 35738222026781)) (lf 136905372803241) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 105015977410596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519691862294538) (lf 1044942872938086468) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 9298276040563618513108) (lf 878304193596047406)) (node (node (lf 3825541157) (lf 990900782491205702) (lf 3825541157) (lf 3825541157)) (lf 14430134471) (lf 2105535) (lf 1117024662070427760))) (node (node (node (lf 11208417415) (lf 9298239969427482083368) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 882786895388934164) (lf 16308920467) (lf 16308920467)) (lf 1990891) (lf 3375433)) (node (node (lf 1237139) (lf 1098983321566609416) (lf 1237139) (lf 1237139)) (node (lf 139101174472861) (lf 882798990016839722) (lf 139101174472861) (lf 139101174472861)) (lf 7449960527) (lf 3539327)) (node (node (lf 1564827) (lf 1004410480183771174) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 9003056064037875679324) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13872528070710259417144) (lf 1135014320159031342)) (node (node (lf 129205167022219) (lf 1099005865245966440) (lf 129205167022219) (lf 129205167022219)) (lf 104576584825608357357961290) (lf 8658034753) (lf 954858784151683088))) (node (node (node (lf 13624500363) (lf 9150422830154240180278) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 8560280123490093989908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6778560549) (lf 3408215)) (node (node (lf 87970997764232) (lf 945860934504169484) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115624304800) (lf 1098986069003108408) (lf 106115624304800) (lf 106115624304800)) (lf 1990771) (lf 131954482479120)) (node (node (lf 1581217) (lf 1004410480989077554) (lf 1581217) (lf 1581217)) (lf 133605361377491) (lf 16846315739) (lf 1135014320964337722)) (node (node (lf 303117) (lf 8117414143935113560072) (lf 303117) (lf 303117)) (lf 68725987057749) (lf 3293449) (lf 1116994970222805008)))) (node (node (node (node (lf 1204359) (lf 1117024657037197328) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 1098955282677268492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 778327) (lf 3457327)) (node (node (lf 5570453523) (lf 9150566950839874437184) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124557991190806554) (lf 891816085010481188) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7047274537) (lf 3211625)) (node (node (lf 85837127663780156267462668) (lf 945860935041040404) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035941177349128326) (lf 8117459212916736180292) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13724918087124272316500) (lf 878307491728326696)) (node (node (lf 8486322021408760414342) (lf 945860937725395004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16443416787) (lf 9445872513900345000124) (lf 1135023667417153620))) (node (node (node (lf 10000343173) (lf 9298140883638609985564) (lf 10000343173) (lf 10000343173)) (node (lf 4362412049) (lf 747678904554389524) (lf 4362412049) (lf 4362412049)) (lf 942183) (lf 3440955)) (node (node (lf 10537312403) (lf 9298240000213807661152) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860061) (lf 1098987168514752548) (lf 68723570860061) (lf 68723570860061)) (lf 1117024664621449384) (lf 3219847)) (node (node (lf 270351) (lf 122608834625572) (lf 270351) (lf 270351)) (node (lf 1663173) (lf 8560235114981610897478) (lf 1663173) (lf 1663173)) (lf 8121147447) (lf 878307492130979886)) (node (node (lf 3825541129) (lf 122609103372362) (lf 3825541129) (lf 3825541129)) (lf 9076798001593970114710) (lf 2056383) (lf 783712100156669968))) (node (node (node (lf 2751602697) (lf 8855274920576303972398) (lf 2751602697) (lf 2751602697)) (node (lf 12685041813) (lf 846758101054357524) (lf 12685041813) (lf 12685041813)) (lf 1990819) (lf 3162443)) (node (node (lf 12282159251) (lf 122604942032908) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 882798992701292586) (lf 516155) (lf 516155)) (lf 16175194343) (lf 95668450738192)) (node (node (lf 1826967) (lf 1099000915765919782) (lf 1826967) (lf 1826967)) (lf 8781650092016033906830) (lf 16712114409) (lf 963877534855512118)) (node (node (lf 1053944578863022218) (lf 8117233999950018412552) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 9224371956933029675210) (lf 17249050865) (lf 1080959575597105168))) (node (node (node (lf 10537246853) (lf 9150449851752004452406) (lf 10537246853) (lf 10537246853)) (node (lf 1107989974220161174) (lf 91263223513124) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 134155989721284) (lf 3539287)) (node (node (lf 6107144219) (lf 1098983321835044876) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 1098987168514752568) (lf 1597507) (lf 1597507)) (lf 16577896691) (lf 783715955829489692)) (node (node (lf 319523) (lf 1044940128856637490) (lf 319523) (lf 319523)) (lf 8929188018558074372242) (lf 16846119099) (lf 981891934036115520)) (node (node (lf 892941) (lf 891787500258377736) (lf 892941) (lf 892941)) (lf 15101305051) (lf 3277077) (lf 963875879145439248)))) (node (node (node (node (lf 1597579) (lf 6863008536317934354460) (lf 1597579) (lf 1597579)) (node (lf 925743) (lf 765688909715030028) (lf 925743) (lf 925743)) (lf 1827031) (lf 3309875)) (node (node (lf 14161191059) (lf 9150666030031676768320) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 1044938474622779428) (lf 102816351084699) (lf 102816351084699)) (lf 7584161833) (lf 3178869)) (node (node (lf 121508719730843) (lf 122605479493652) (lf 121508719730843) (lf 121508719730843)) (node (lf 4765294601) (lf 8117477227315245695044) (lf 4765294601) (lf 4765294601)) (lf 139104933028069) (lf 981891932425502760)) (node (node (lf 31338833174565) (lf 1004411581708681284) (lf 31338833174565) (lf 31338833174565)) (lf 16443416773) (lf 1056879) (lf 1135024766928781398))) (node (node (node (lf 1105927) (lf 8855220874082240544808) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 891794094777729044) (lf 1466419) (lf 1466419)) (lf 1925349) (lf 3440961)) (node (node (lf 14295474325) (lf 1004400582565707784) (lf 14295474325) (lf 14295474325)) (node (lf 8389107741) (lf 115455969345572) (lf 8389107741) (lf 8389107741)) (lf 16040943787) (lf 3441021)) (node (node (lf 86441664369572614215221262) (lf 120959097602084) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810629) (lf 1044943972449714246) (lf 1810629) (lf 1810629)) (lf 16577880279) (lf 963877534318641198)) (node (node (lf 15570641062) (lf 115461539594322) (lf 15570641062) (lf 15570641062)) (lf 2040023) (lf 1958079) (lf 864783491727163408))) (node (node (node (lf 92368171745412) (lf 8043645202929371578414) (lf 92368171745412) (lf 92368171745412)) (node (lf 12617924756) (lf 882786898073387028) (lf 12617924756) (lf 12617924756)) (lf 7852597349) (lf 3440975)) (node (node (lf 14429905047) (lf 1004396184787566604) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 9003001993354556440618) (lf 1564859) (lf 1564859)) (lf 16040911023) (lf 105564055535632)) (node (node (lf 4362346525) (lf 945860936517435434) (lf 4362346525) (lf 4362346525)) (lf 16107962574) (lf 8389615723) (lf 1135014320695902262)) (node (node (lf 352269) (lf 891787497707962376) (lf 352269) (lf 352269)) (lf 9224371956382669815962) (lf 17249018049) (lf 864791188308672528))) (node (node (node (lf 5301739535) (lf 9150566947541339553850) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 93462246801444) (lf 66524279136297) (lf 66524279136297)) (lf 6912794663) (lf 3318163)) (node (node (lf 12550643867) (lf 1004393986301149204) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 1098999263142838328) (lf 1614019) (lf 1614019)) (lf 16577880275) (lf 878307490923020316)) (node (node (lf 1466531) (lf 107764957872184) (lf 1466531) (lf 1466531)) (lf 51132995625029) (lf 68727329366109) (lf 1116999922857476160)) (node (node (lf 7315365901) (lf 1044909887589253128) (lf 7315365901) (lf 7315365901)) (lf 121510733455517) (lf 3490077) (lf 1116998268757737488))))) (node (node (node (node (node (lf 155659) (lf 1117009263874179088) (lf 155659) (lf 155659)) (node (lf 96218744414351) (lf 846753699786424332) (lf 96218744414351) (lf 96218744414351)) (lf 15101304989) (lf 3260709)) (node (node (lf 927837190347636870) (lf 8265096213702441074752) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1405189058732695592) (lf 93465736462372) (lf 1405189058732695592) (lf 1405189058732695592)) (lf 16040911047) (lf 3490145)) (node (node (lf 14698373275) (lf 122605479067668) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 882808888305942588) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9224480056519836713138) (lf 1008913529384468508)) (node (node (lf 88859811120682653817520134) (lf 122609640030264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 64327135158293) (lf 114852675792889672658288700) (lf 1008919579315667022))) (node (node (node (lf 2483101701) (lf 9150449837458353291292) (lf 2483101701) (lf 2483101701)) (node (lf 7583686673) (lf 882782500026875916) (lf 7583686673) (lf 7583686673)) (lf 12987084341976450695200) (lf 3178809)) (node (node (lf 1243008891726479364) (lf 9298140914424935563348) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227823600260169882) (lf 945863679390810148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136905372803301) (lf 3252619)) (node (node (lf 121508719730829) (lf 122606955348004) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663051) (lf 8560280149878373056580) (lf 1663051) (lf 1663051)) (lf 16980549861) (lf 819750800632234030)) (node (node (lf 7046766631) (lf 1098986074036666436) (lf 7046766631) (lf 7046766631)) (lf 12617996332616565440534) (lf 2105591) (lf 1080987068958376032))) (node (node (node (lf 13355786375) (lf 8855301938875533361192) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 1098959680723779604) (lf 16308953267) (lf 16308953267)) (lf 1990887) (lf 3260741)) (node (node (lf 14295474325) (lf 945860934235734024) (lf 14295474325) (lf 14295474325)) (node (lf 139100906021021) (lf 891803990382542886) (lf 139100906021021) (lf 139100906021021)) (lf 1957999) (lf 3441023)) (node (node (lf 1826977) (lf 134153237332004) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 8560280157574954451026) (lf 61028197556295) (lf 61028197556295)) (lf 66528306077753) (lf 1116988376039227438)) (node (node (lf 32438747488267) (lf 122610311331932) (lf 32438747488267) (lf 32438747488267)) (lf 1794139) (lf 8658067521) (lf 837765192095219728))) (node (node (node (lf 13624254603) (lf 8855446057362144362542) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 9002902902068126203924) (lf 1499191) (lf 1499191)) (lf 7315693605) (lf 3293523)) (node (node (lf 1319061) (lf 891817738975625228) (lf 1319061) (lf 1319061)) (node (lf 4362543137) (lf 945863679390810168) (lf 4362543137) (lf 4362543137)) (lf 16175194345) (lf 119859854393360)) (node (node (lf 1319069) (lf 122606955888682) (lf 1319069) (lf 1319069)) (lf 102158438020455122562727954) (lf 16980599019) (lf 981891933633462330)) (node (node (lf 7315365931) (lf 882780298319167496) (lf 7315365931) (lf 7315365931)) (lf 68725718605909) (lf 3285391) (lf 864793387331960848)))) (node (node (node (node (lf 1335429) (lf 1080987063388209168) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260774) (lf 990868890009763852) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9298167940976811344028) (lf 3211559)) (node (node (lf 3422724115) (lf 8855401031261475225664) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 127550328602660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15503777959) (lf 3228003)) (node (node (lf 51131384569877) (lf 1004411578487455764) (lf 51131384569877) (lf 51131384569877)) (node (lf 5839118407) (lf 990895279363031100) (lf 5839118407) (lf 5839118407)) (lf 68727597867093) (lf 878297596123529256)) (node (node (lf 100617059360903) (lf 134155384815672) (lf 100617059360903) (lf 100617059360903)) (lf 64327135043605) (lf 139104664395965) (lf 981901280086278228))) (node (node (node (lf 4630683653) (lf 9298113862040845713436) (lf 4630683653) (lf 4630683653)) (node (lf 532497) (lf 990868891083964428) (lf 532497) (lf 532497)) (lf 843877) (lf 3326265)) (node (node (lf 1243039678521843716) (lf 9298140915524447191126) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 68723839311931) (lf 1098986069003108388) (lf 68723839311931) (lf 68723839311931)) (lf 1117024664621465828) (lf 3506553)) (node (node (lf 8117414157133615890572) (lf 107764957872164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291233317385788735498) (lf 9003056050843736145988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023543) (lf 864786790262095907)) (node (node (lf 2751766537) (lf 108864469827654) (lf 2751766537) (lf 2751766537)) (lf 16577650899) (lf 2056439) (lf 1135039060579942512))) (node (node (node (lf 13355901063) (lf 7084369475098456277038) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 945837291111645204) (lf 102816619585683) (lf 102816619585683)) (lf 1925315) (lf 3424585)) (node (node (lf 1237127) (lf 1099000913752653832) (lf 1237127) (lf 1237127)) (node (lf 16980091037) (lf 846770195682263082) (lf 16980091037) (lf 16980091037)) (lf 7449927759) (lf 116561319460899)) (node (node (lf 1826971) (lf 1004411579695415334) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 1098999263142969436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130805) (lf 878304194132918326)) (node (node (lf 837765199679471754) (lf 134155384815724) (lf 837765199679471754) (lf 837765199679471754)) (lf 104576584825608357357961242) (lf 8657969249) (lf 963865983540641808))) (node (node (node (lf 1155085) (lf 9297996782744185028662) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 990873289130475540) (lf 100617327796375) (lf 100617327796375)) (lf 16443580645) (lf 3424599)) (node (node (lf 1269787) (lf 1004418175020449804) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151776) (lf 945864778902454328) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7852679251) (lf 136352529055760)) (node (node (lf 1843361) (lf 945860937054306354) (lf 1843361) (lf 1843361)) (lf 133605092909203) (lf 16846315707) (lf 927848738507571264)) (node (node (lf 892965) (lf 846751503984590856) (lf 892965) (lf 892965)) (lf 53332555767837) (lf 3457297) (lf 1135009369000722448)))) (node (node (node (node (lf 1597575) (lf 1135039055815114768) (lf 1597575) (lf 1597575)) (node (lf 385065) (lf 747674511205515276) (lf 385065) (lf 385065)) (lf 778319) (lf 3506479)) (node (node (lf 10134659219) (lf 8855446067257749012544) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 909830483788398628) (lf 103916399648939) (lf 103916399648939)) (lf 8121032805) (lf 3260777)) (node (node (lf 85837127663781805736230924) (lf 1004418175557320724) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575395639430) (lf 8560181070686570725444) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13724936101522781798484) (lf 927848736896958504)) (node (node (lf 8486322024707295297670) (lf 1004418178241675324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 134705007206611) (lf 1153060609606779068) (lf 981902379597906006))) (node (node (node (lf 13221568645) (lf 9298167905236374257692) (lf 13221568645) (lf 13221568645)) (node (lf 7583834153) (lf 765693303332306964) (lf 7583834153) (lf 7583834153)) (lf 942187) (lf 3506491)) (node (node (lf 117108525670547) (lf 860268901815189512) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 945866977925742628) (lf 4362575901) (lf 4362575901)) (lf 1925227) (lf 3375485)) (node (node (lf 221207) (lf 122609103093796) (lf 221207) (lf 221207)) (node (lf 1663117) (lf 8560280150977884684358) (lf 1663117) (lf 1663117)) (lf 7986667575) (lf 927848737299611694)) (node (node (lf 7046897705) (lf 1099000918181838922) (lf 7046897705) (lf 7046897705)) (lf 1761493) (lf 2023663) (lf 864776894657298448))) (node (node (node (lf 9740061023700435124228) (lf 7600923345159537033262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16443220147) (lf 7305793440084505690132) (lf 16443220147) (lf 16443220147)) (lf 8929278100447367282850) (lf 3244363)) (node (node (lf 14429642899) (lf 860278797688422412) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 8117459198623085019178) (lf 516151) (lf 516151)) (lf 16175194319) (lf 107214061027344)) (node (node (lf 8191210140627507527822) (lf 860285396771553322) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1843407) (lf 17249018089) (lf 981891933365026870)) (node (node (lf 8633913991695749628042) (lf 765686706262540296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8191345281055680184474) (lf 17249050849) (lf 1116988373152940048))) (node (node (node (lf 85771370446980) (lf 9298023804341949300790) (lf 85771370446980) (lf 85771370446980)) (node (lf 1107989974220062870) (lf 846767993437601828) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1892455) (lf 3359067)) (node (node (lf 6107389979) (lf 1099000914021089292) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 990907372917112888) (lf 565315) (lf 565315)) (lf 16846332147) (lf 878297595318222876)) (node (node (lf 417827) (lf 105015306715186) (lf 417827) (lf 417827)) (lf 8929206032956583854226) (lf 9298289549712696230074) (lf 1008913531800387648)) (node (node (lf 4093943821) (lf 8117513223126915891208) (lf 4093943821) (lf 4093943821)) (lf 139103322218715) (lf 3293461) (lf 981890277923356688)))) (node (node (node (node (lf 1335443) (lf 9150404801462079504412) (lf 1335443) (lf 1335443)) (node (lf 4362461225) (lf 891789696731381772) (lf 4362461225) (lf 4362461225)) (lf 1827023) (lf 3359031)) (node (node (lf 12013756563) (lf 9298239982621621616704) (lf 12013756563) (lf 12013756563)) (node (lf 7010609527555859234970) (lf 103361341259812) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8121032745) (lf 3195253)) (node (node (lf 88521223348365) (lf 1098983322371915796) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047012361) (lf 909834884116725828) (lf 7047012361) (lf 7047012361)) (lf 139104933028053) (lf 1008913530189774888)) (node (node (lf 22542605918217) (lf 1004418178778546244) (lf 22542605918217) (lf 22542605918217)) (lf 14295802005) (lf 1007727) (lf 1008926176385433690))) (node (node (node (lf 4765048839) (lf 7084369471799921393704) (lf 4765048839) (lf 4765048839)) (node (lf 11289668611578869858322) (lf 909808493555646484) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1990885) (lf 3506497)) (node (node (lf 1220741) (lf 105012487716872) (lf 1220741) (lf 1220741)) (node (lf 12953559227) (lf 120953527566372) (lf 12953559227) (lf 12953559227)) (lf 16846250155) (lf 3506557)) (node (node (lf 1319067) (lf 122610311200804) (lf 1319067) (lf 1319067)) (node (lf 1613965) (lf 1098987168515063878) (lf 1613965) (lf 1613965)) (lf 16577650871) (lf 981891932828155950)) (node (node (lf 127554691580040) (lf 122609640243282) (lf 127554691580040) (lf 127554691580040)) (lf 1843413) (lf 9445859000902036996286) (lf 1080956277062172688))) (node (node (node (lf 5033517067) (lf 8265006131814288850990) (lf 5033517067) (lf 5033517067)) (node (lf 16376103090) (lf 9002893894868871446548) (lf 16376103090) (lf 16376103090)) (lf 7047258181) (lf 3457359)) (node (node (lf 10134659209) (lf 860285394758287372) (lf 10134659209) (lf 10134659209)) (node (lf 1564855) (lf 1044928579286925354) (lf 1564855) (lf 1564855)) (lf 16040714415) (lf 107215269134352)) (node (node (lf 6509830173) (lf 1004418177033715754) (lf 6509830173) (lf 6509830173)) (lf 1728595) (lf 8389615707) (lf 878307492936286266)) (node (node (lf 892971) (lf 1044909887320260616) (lf 892971) (lf 892971)) (lf 1810525) (lf 17248952545) (lf 954863182198259728))) (node (node (node (lf 5301985295) (lf 9150666026733141884986) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023593) (lf 846770192460890148) (lf 66524816023593) (lf 66524816023593)) (lf 16040927463) (lf 3375457)) (node (node (lf 14698127515) (lf 860280997248581652) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1099005860212703288) (lf 1630403) (lf 1630403)) (lf 16577880243) (lf 927848736091652124)) (node (node (lf 10773348921001831055364) (lf 107758515421240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 64327672045651) (lf 68727329366077) (lf 1135014321366990912)) (node (node (lf 1433647) (lf 666609713080860684) (lf 1433647) (lf 1433647)) (lf 16980353243) (lf 3522845) (lf 1135012667535654928))))) (node (node (node (node (node (lf 1106053) (lf 1135023662652096528) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 882782497342259212) (lf 131403384971431) (lf 131403384971431)) (lf 16980353237) (lf 3309861)) (node (node (lf 1140957193) (lf 8855392024062220468288) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 103358120001572) (lf 1531963) (lf 1531963)) (lf 16040911015) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 882810540257738772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369674949) (lf 8117459208518689669180) (lf 15369674949) (lf 15369674949)) (lf 2007157) (lf 1080971123422527516)) (node (node (lf 100617059377319) (lf 127556167467064) (lf 100617059377319) (lf 100617059377319)) (lf 64327672045637) (lf 114852675792889672121417788) (lf 1080977173353726030))) (node (node (node (lf 4630585349) (lf 9298086840443081441308) (lf 4630585349) (lf 4630585349)) (node (lf 532521) (lf 891789699281633292) (lf 532521) (lf 532521)) (lf 1585337444088922144) (lf 3211577)) (node (node (lf 1243039678521843730) (lf 8855446078252865290324) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1548349) (lf 990899676335603748) (lf 1548349) (lf 1548349)) (lf 132506789388457) (lf 3375481)) (node (node (lf 8117288054694580748428) (lf 105015306240036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979639883) (lf 990899677409542212) (lf 58829979639883) (lf 58829979639883)) (lf 16980549845) (lf 878301994572759086)) (node (node (lf 31338833174537) (lf 1099000917779185732) (lf 31338833174537) (lf 31338833174537)) (lf 12618104422856248672278) (lf 2105583) (lf 1117015865977405536))) (node (node (node (lf 11208351879) (lf 9150449844055423057960) (lf 11208351879) (lf 11208351879)) (node (lf 12550824083) (lf 7305676346494193844244) (lf 12550824083) (lf 12550824083)) (lf 1892547) (lf 3293509)) (node (node (lf 1237015) (lf 990896930509520904) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1044926379994841126) (lf 12953559197) (lf 12953559197)) (lf 7584211023) (lf 3473791)) (node (node (lf 1269911) (lf 134155384815652) (lf 1269911) (lf 1269911)) (node (lf 61028197556239) (lf 990907373990936658) (lf 61028197556239) (lf 61028197556239)) (lf 13872528070710259515496) (lf 1116999921649516590)) (node (node (lf 102816082649227) (lf 1098999263142838335) (lf 102816082649227) (lf 102816082649227)) (lf 51133398278219) (lf 8658034801) (lf 864786790262095888))) (node (node (node (lf 11476787339) (lf 9298239972726016966702) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 8117513229723985657876) (lf 31339772796967) (lf 31339772796967)) (lf 7852564549) (lf 3424597)) (node (node (lf 1220745) (lf 909832137485139980) (lf 1220745) (lf 1220745)) (node (lf 8657575993) (lf 990899676335603768) (lf 8657575993) (lf 8657575993)) (lf 17248952553) (lf 123158389325840)) (node (node (lf 12953329821) (lf 105015306289202) (lf 12953329821) (lf 12953329821)) (lf 133605361361107) (lf 16980599003) (lf 1008913531397734458)) (node (node (lf 7315218445) (lf 945830694041878536) (lf 7315218445) (lf 7315218445)) (lf 51133398294557) (lf 3318163) (lf 954865381221548048)))) (node (node (node (node (lf 1597573) (lf 1117015860944044048) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 1044912086343516172) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 794719) (lf 3309863)) (node (node (lf 5570207763) (lf 9298122889031309770816) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 7248216100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1908841) (lf 3260771)) (node (node (lf 85837127663781805736280084) (lf 909832138022010900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575865442498) (lf 1044938474891575356) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 112434676557187077582389332) (lf 878301994170105896)) (node (node (lf 8486322024707362447522) (lf 882810542942093372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 12544308438262509764628) (lf 1153060609606975708) (lf 1008922877850550356))) (node (node (node (lf 4630814725) (lf 9298122869240100470812) (lf 4630814725) (lf 4630814725)) (node (lf 925761) (lf 1044912086612508684) (lf 925761) (lf 925761)) (lf 942181) (lf 3359035)) (node (node (lf 10537312403) (lf 9298167939321234718810) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 1044943972181000228) (lf 4094124061) (lf 4094124061)) (lf 1117020816129425576) (lf 3539321)) (node (node (lf 270363) (lf 122608700391460) (lf 270363) (lf 270363)) (node (lf 15772377291) (lf 1098986069003436100) (lf 15772377291) (lf 15772377291)) (lf 8121147507) (lf 864786796906020910)) (node (node (lf 7046766629) (lf 1098987173548294214) (lf 7046766629) (lf 7046766629)) (lf 16577650887) (lf 2056431) (lf 1135043458626453624))) (node (node (node (lf 13356032135) (lf 7822239238048180518958) (lf 13356032135) (lf 13356032135)) (node (lf 133603213598867) (lf 1044916484390191124) (lf 133603213598867) (lf 133603213598867)) (lf 1925283) (lf 3457353)) (node (node (lf 1499287) (lf 860268902083624972) (lf 1499287) (lf 1499287)) (node (lf 1135012671898730652) (lf 7305793452179133595690) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7449731119) (lf 107212852920336)) (node (node (lf 1237135) (lf 1004418176765280294) (lf 1237135) (lf 1237135)) (lf 13893198023) (lf 16712130793) (lf 927848737836482614)) (node (node (lf 1053944579064422562) (lf 630578717038575624) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 104576584825608357357895706) (lf 8657838145) (lf 981880382318559248))) (node (node (node (lf 1946296333) (lf 7822284278442500816950) (lf 1946296333) (lf 1946296333)) (node (lf 855784546461073558) (lf 9003001981259928535060) (lf 855784546461073558) (lf 855784546461073558)) (lf 15638241477) (lf 3473751)) (node (node (lf 1946378251) (lf 990896930777956364) (lf 1946378251) (lf 1946378251)) (node (lf 1153027620231151776) (lf 990900775847247928) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7852679219) (lf 138551552344080)) (node (node (lf 15101075617) (lf 1004418177570586674) (lf 15101075617) (lf 15101075617)) (lf 8929206034056162730178) (lf 16846250203) (lf 954870336271843392)) (node (node (lf 499725) (lf 8117450172732132589576) (lf 499725) (lf 499725)) (lf 68725987057693) (lf 3178773) (lf 927847081589604368)))) (node (node (node (node (lf 1204363) (lf 7084333436405832597532) (lf 1204363) (lf 1204363)) (node (lf 532527) (lf 765688906225369100) (lf 532527) (lf 532527)) (lf 1843423) (lf 3162419)) (node (node (lf 10403094675) (lf 9150593972437638709312) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 945859281344233508) (lf 103916399583387) (lf 103916399583387)) (lf 8121098345) (lf 3285391)) (node (node (lf 86322065875085) (lf 990896931314827284) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 891820485607211076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712114419) (lf 954870334661230632)) (node (node (lf 1384489) (lf 1044940129527726140) (lf 1384489) (lf 1384489)) (lf 14832804037) (lf 1139548161054572732) (lf 1008923977362178134))) (node (node (node (lf 10000375941) (lf 6715398561528040243240) (lf 10000375941) (lf 10000375941)) (node (lf 7583637521) (lf 846758097832935444) (lf 7583637521) (lf 7583637521)) (lf 106994141370981130044981282) (lf 3522875)) (node (node (lf 10537312389) (lf 1004384089891045384) (lf 10537312389) (lf 10537312389)) (node (lf 8389140541) (lf 111057922768932) (lf 8389140541) (lf 8389140541)) (lf 7315742795) (lf 3391869)) (node (node (lf 221199) (lf 115461539381284) (lf 221199) (lf 221199)) (node (lf 13624713357) (lf 990900776921169990) (lf 13624713357) (lf 13624713357)) (lf 16712130775) (lf 954858789453594670)) (node (node (lf 128104447402121) (lf 990907379560972370) (lf 128104447402121) (lf 128104447402121)) (lf 16711950551) (lf 2023647) (lf 1080949679992307728))) (node (node (node (lf 11342520455) (lf 7822284274044454305838) (lf 11342520455) (lf 11342520455)) (node (lf 16443138197) (lf 7748515297854340235284) (lf 16443138197) (lf 16443138197)) (lf 1876069) (lf 3293515)) (node (node (lf 12282159239) (lf 1004393985764278284) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 891806191956049962) (lf 516143) (lf 516143)) (lf 16175194287) (lf 107214597963792)) (node (node (lf 1318945) (lf 105014769418282) (lf 1318945) (lf 1318945)) (lf 1974479) (lf 1153058410315284712) (lf 1008913531129298998)) (node (node (lf 352293) (lf 846751500763168776) (lf 352293) (lf 352293)) (lf 9224371956933029675162) (lf 17249050817) (lf 1135002771930857488))) (node (node (node (lf 1171471) (lf 8855392018564662329398) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1044926379994693668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047274567) (lf 3391835)) (node (node (lf 10537361555) (lf 105013292859412) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 1044950569250865208) (lf 614467) (lf 614467)) (lf 16443662547) (lf 878301993364799516)) (node (node (lf 1368227) (lf 122607492759602) (lf 1368227) (lf 1368227)) (lf 8929206034056095482002) (lf 2072701) (lf 1080969474624847936)) (node (node (lf 7315365925) (lf 8560280116893024223240) (lf 7315365925) (lf 7315365925)) (lf 123709890977949) (lf 3326229) (lf 1008911876090232848)))) (node (node (node (node (lf 1597587) (lf 7822284264148849655836) (lf 1597587) (lf 1597587)) (node (lf 7583686697) (lf 1044912086343680012) (lf 7583686697) (lf 7583686697)) (lf 1843297) (lf 3424567)) (node (node (lf 14161436819) (lf 9298140911126400680014) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 1098981670956531748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 108807751488355205487820840) (lf 3277173)) (node (node (lf 103914654638221) (lf 1099000914557960212) (lf 103914654638221) (lf 103914654638221)) (node (lf 7046995977) (lf 9002920942854914785348) (lf 7046995977) (lf 7046995977)) (lf 16980582645) (lf 1080971124227833896)) (node (node (lf 57727112241189) (lf 990899676335603775) (lf 57727112241189) (lf 57727112241189)) (lf 9003002017000365523092) (lf 974959) (lf 1080983770423492698))) (node (node (node (lf 9597689991) (lf 8855256902879259574312) (lf 9597689991) (lf 9597689991)) (node (lf 11289920813158002606098) (lf 945837291111481364) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1876163) (lf 3522881)) (node (node (lf 1745045) (lf 860290892048072712) (lf 1745045) (lf 1745045)) (node (lf 139101174472891) (lf 127550597431332) (lf 139101174472891) (lf 139101174472891)) (lf 15772246187) (lf 3359103)) (node (node (lf 1319063) (lf 127556167467044) (lf 1319063) (lf 1319063)) (node (lf 1810573) (lf 9003002010946742485066) (lf 1810573) (lf 1810573)) (lf 9150697582724241866934) (lf 1008913530592428078)) (node (node (lf 15570641032) (lf 1098993770618060882) (lf 15570641032) (lf 15570641032)) (lf 2040021) (lf 2105473) (lf 1116985074618007568))) (node (node (node (lf 9597722763) (lf 8855301942174068244526) (lf 9597722763) (lf 9597722763)) (node (lf 134153036513428) (lf 7748524305053594992660) (lf 134153036513428) (lf 134153036513428)) (lf 7047258149) (lf 3490127)) (node (node (lf 1237141) (lf 105012756152332) (lf 1237141) (lf 1237141)) (node (lf 1564847) (lf 9003001997752602951730) (lf 1564847) (lf 1564847)) (lf 8855513644349823500462) (lf 113262784528400)) (node (node (lf 4362346513) (lf 990896932791222314) (lf 4362346513) (lf 4362346513)) (lf 50033618231379) (lf 8389615675) (lf 927848738104918074)) (node (node (lf 4093992997) (lf 74774038741000) (lf 4093992997) (lf 4093992997)) (lf 53332555817045) (lf 17248952513) (lf 981884780365135888))) (node (node (node (lf 11745222795) (lf 8855365002464456196160) (lf 11745222795) (lf 11745222795)) (node (lf 1405158271937331240) (lf 882798990016725028) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 16577798375) (lf 3408225)) (node (node (lf 14698111123) (lf 860285395295158292) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 7305793462074738245692) (lf 1663171) (lf 1663171)) (lf 16846315731) (lf 954870333855924252)) (node (node (lf 1368103) (lf 122608700391480) (lf 1368103) (lf 1368103)) (lf 51132995624981) (lf 68726792364093) (lf 954876383787122766)) (node (node (lf 3154468903) (lf 666609717912698892) (lf 3154468903) (lf 3154468903)) (lf 14832853149) (lf 3359007) (lf 1080977167783411728))))) (node (node (node (node (node (lf 1138821) (lf 1080981565829988368) (lf 1138821) (lf 1138821)) (node (lf 131403384971407) (lf 891789696731217932) (lf 131403384971407) (lf 131403384971407)) (lf 14832803997) (lf 3326245)) (node (node (lf 10035172900632860393480) (lf 9150539929242110165056) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 107756703383588) (lf 33539064487979) (lf 33539064487979)) (lf 16577781959) (lf 3539297)) (node (node (lf 1286173) (lf 1004410478975811604) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 891816087560699964) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 68727597867123) (lf 1116999920441557020)) (node (node (lf 96218610196615) (lf 12818677816) (lf 96218610196615) (lf 96218610196615)) (lf 51132995510293) (lf 139105067049149) (lf 1135020368882270286))) (node (node (node (lf 4630618117) (lf 8043735265026314502172) (lf 4630618117) (lf 4630618117)) (node (lf 335889) (lf 945832894810177548) (lf 335889) (lf 335889)) (lf 1843421) (lf 3277113)) (node (node (lf 1243039678052057092) (lf 9298167936022699835476) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575931) (lf 1044942872669356068) (lf 4362575931) (lf 4362575931)) (lf 136904835899561) (lf 3424633)) (node (node (lf 8117414157133615939732) (lf 12818251812) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519692063694914) (lf 9003002007648207601732) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16443547861) (lf 837765199141748782)) (node (node (lf 57728185999399) (lf 1004418178912763974) (lf 57728185999399) (lf 57728185999399)) (lf 12618104422856248573974) (lf 2105567) (lf 1135030264486920288))) (node (node (node (lf 13355835527) (lf 9150666016837537234984) (lf 13355835527) (lf 13355835527)) (node (lf 16308986035) (lf 765693307761541140) (lf 16308986035) (lf 16308986035)) (lf 1892515) (lf 3342661)) (node (node (lf 5838921751) (lf 105012488142856) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 846767996659007526) (lf 16980123837) (lf 16980123837)) (lf 7584210991) (lf 3506559)) (node (node (lf 1269903) (lf 860280998456541222) (lf 1269903) (lf 1269903)) (node (lf 12322848423038629232654) (lf 9003056058540317540434) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13872528070710259515448) (lf 1135002774548742190)) (node (node (lf 129205167055019) (lf 1099005860212703295) (lf 129205167055019) (lf 129205167055019)) (lf 67626072694859) (lf 8658034785) (lf 927837185984806928))) (node (node (node (lf 11476885643) (lf 7084387493895012302902) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 9002956945263654748180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564517) (lf 3359063)) (node (node (lf 1319049) (lf 1004413776973873164) (lf 1319049) (lf 1319049)) (node (lf 96718788228421268288241696) (lf 1044942872669356088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 140753663541480) (lf 131952334995472)) (node (node (lf 15100813469) (lf 882810542271004722) (lf 15100813469) (lf 15100813469)) (lf 133604958691475) (lf 16980598971) (lf 1080971125435793466)) (node (node (lf 499749) (lf 1098953083654176776) (lf 499749) (lf 499749)) (lf 68725718605853) (lf 3350935) (lf 1080966172666970128)))) (node (node (node (node (lf 1138823) (lf 1135030259721961488) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 76973061996556) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 778331) (lf 3408175)) (node (node (lf 5570256915) (lf 8265123235300205346880) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 882808885621522468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8121032807) (lf 3309923)) (node (node (lf 85837127663781805736280076) (lf 1004413777510744084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583311200390) (lf 7748524331441874059332) (lf 963883583311200390) (lf 963883583311200390)) (lf 13724936103172250681444) (lf 878304193193394216)) (node (node (lf 8486285992611741450374) (lf 891817742196850748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14295916741) (lf 1153060609606975676) (lf 1080980471888609364))) (node (node (node (lf 9463472261) (lf 8265123215508996046876) (lf 9463472261) (lf 9463472261)) (node (lf 925713) (lf 1098955282677858316) (lf 925713) (lf 925713)) (lf 876647) (lf 3391803)) (node (node (lf 1220755) (lf 9150666047623862812768) (lf 1220755) (lf 1220755)) (node (lf 8389107771) (lf 108858899480612) (lf 8389107771) (lf 8389107771)) (lf 1117024664621465768) (lf 3187075)) (node (node (lf 270359) (lf 108864469516324) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 8117513257211776352326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147479) (lf 864786790463569966)) (node (node (lf 31338833158153) (lf 1099000917913403462) (lf 31338833158153) (lf 31338833158153)) (lf 14430036119) (lf 2056415) (lf 756690501989793808))) (node (node (node (lf 1122313) (lf 7084387489496965791790) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 1098959680723943444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990851) (lf 3490121)) (node (node (lf 1761431) (lf 105012755988492) (lf 1761431) (lf 1761431)) (node (lf 532543) (lf 8117450191423830261802) (lf 532543) (lf 532543)) (lf 16175194347) (lf 107213658325008)) (node (node (lf 1564823) (lf 105014501408806) (lf 1564823) (lf 1564823)) (lf 16040714439) (lf 17249018101) (lf 954870335600754742)) (node (node (lf 1053937981793255562) (lf 630578721870413832) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 121510733439179) (lf 17249050873) (lf 1008901980485435408))) (node (node (node (lf 10537246859) (lf 8855301946572114755638) (lf 10537246859) (lf 10537246859)) (node (lf 1107989974220161190) (lf 9003056024455457079316) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16443547845) (lf 3490135)) (node (node (lf 3959660571) (lf 122604942622732) (lf 3959660571) (lf 3959660571)) (node (lf 140750441922720) (lf 1044943972181000248) (lf 140750441922720) (lf 140750441922720)) (lf 7718199347) (lf 878294296783290396)) (node (node (lf 303139) (lf 990896933328093234) (lf 303139) (lf 303139)) (lf 8043744303020015894674) (lf 16846250171) (lf 963877535526600768)) (node (node (lf 892989) (lf 882780301003620360) (lf 892989) (lf 892989)) (lf 68725718556701) (lf 3195157) (lf 954868679756480528)))) (node (node (node (node (lf 1335435) (lf 8855220867485170778140) (lf 1335435) (lf 1335435)) (node (lf 385041) (lf 6936741460621285212172) (lf 385041) (lf 385041)) (lf 1827035) (lf 3195187)) (node (node (lf 12013707411) (lf 9298167925027583557696) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 990895278289027108) (lf 138001394393259) (lf 138001394393259)) (lf 66528037642281) (lf 3482023)) (node (node (lf 103914386186381) (lf 105013293449236) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047012421) (lf 9002902928456405270596) (lf 7047012421) (lf 7047012421)) (lf 16443662549) (lf 963877533915988008)) (node (node (lf 2751782949) (lf 1098983325056270396) (lf 2751782949) (lf 2751782949)) (lf 16443482325) (lf 1153060609204125884) (lf 1080981571400237142))) (node (node (node (lf 13221666949) (lf 7084333443002902364200) (lf 13221666949) (lf 13221666949)) (node (lf 7583834129) (lf 882786895388770324) (lf 7583834129) (lf 7583834129)) (lf 1892581) (lf 3350935)) (node (node (lf 1286293) (lf 105012487553032) (lf 1286293) (lf 1286293)) (node (lf 68723839311901) (lf 990907372917112868) (lf 68723839311901) (lf 68723839311901)) (lf 7181262891) (lf 3416479)) (node (node (lf 188431) (lf 122609640030244) (lf 188431) (lf 188431)) (node (lf 14832722061) (lf 9003002008747719229510) (lf 14832722061) (lf 14832722061)) (lf 16712130743) (lf 954870335063883822)) (node (node (lf 11342758024) (lf 1044950575089516626) (lf 11342758024) (lf 11342758024)) (lf 1843415) (lf 1958111) (lf 783718697226534928))) (node (node (node (lf 11342520453) (lf 7896071250339426730030) (lf 11342520453) (lf 11342520453)) (node (lf 16443220117) (lf 8117450179329202356244) (lf 16443220117) (lf 16443220117)) (lf 7315726437) (lf 3359055)) (node (node (lf 14429642887) (lf 860280996711710732) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 945849387484594218) (lf 1581247) (lf 1581247)) (lf 16040943791) (lf 107214866432016)) (node (node (lf 2214830097) (lf 882810541734133802) (lf 2214830097) (lf 2214830097)) (lf 1974497) (lf 2056315) (lf 1080971125167358006)) (node (node (lf 499755) (lf 882780298319003656) (lf 499755) (lf 499755)) (lf 9224371956933029609626) (lf 17249018097) (lf 837769590141796368))) (node (node (node (lf 3154255887) (lf 8265006138411358617658) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 91266713174052) (lf 66524816023607) (lf 66524816023607)) (lf 7047274535) (lf 3490139)) (node (node (lf 10537361547) (lf 122605478903828) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 1098993765584617528) (lf 680003) (lf 680003)) (lf 16443662515) (lf 878304192388087836)) (node (node (lf 1400995) (lf 1099000916571226162) (lf 1400995) (lf 1400995)) (lf 1744981) (lf 68727732019293) (lf 1080971125838446656)) (node (node (lf 7315169293) (lf 9003001974662858768392) (lf 7315169293) (lf 7315169293)) (lf 14832853205) (lf 3391773) (lf 1080969471201902608)))) (node (node (node (node (lf 7158066364012550996100) (lf 8043645193033766928412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362461201) (lf 76973062160396) (lf 4362461201) (lf 4362461201)) (lf 1585337444088922204) (lf 3506487)) (node (node (lf 7748434236364146507923) (lf 9298167932724164952142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 891820483057057828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136905372803303) (lf 3309941)) (node (node (lf 103914386137229) (lf 105014500835364) (lf 103914386137229) (lf 103914386137229)) (node (lf 180326886850628) (lf 8117513256112264724548) (lf 180326886850628) (lf 180326886850628)) (lf 136905641205973) (lf 1116999921246863400)) (node (node (lf 3825541159) (lf 107764958199876) (lf 3825541159) (lf 3825541159)) (lf 1761367) (lf 115457138689183988937637950) (lf 1117012567442522202))) (node (node (node (lf 10134560903) (lf 7822257249148155150376) (lf 10134560903) (lf 10134560903)) (node (lf 12550856883) (lf 990873288056274964) (lf 12550856883) (lf 12550856883)) (lf 1876131) (lf 3547567)) (node (node (lf 10537312389) (lf 882810539452432392) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 134148204101668) (lf 12685107357) (lf 12685107357)) (lf 1126030764498567338) (lf 3383707)) (node (node (lf 1319055) (lf 12818677796) (lf 1319055) (lf 1319055)) (node (lf 120959836651660) (lf 9003056054142271029322) (lf 120959836651660) (lf 120959836651660)) (lf 2039929) (lf 1080959579020197934)) (node (node (lf 1400875) (lf 1099000918718709842) (lf 1400875) (lf 1400875)) (lf 2040033) (lf 8658067577) (lf 1134999473395925008))) (node (node (node (lf 10403029131) (lf 9150449847353957941294) (lf 10403029131) (lf 10403029131)) (node (lf 16376021140) (lf 8117459186528457113620) (lf 16376021140) (lf 16376021140)) (lf 7852630117) (lf 3162451)) (node (node (lf 1237129) (lf 122604942196748) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 103361341259832) (lf 1581121) (lf 1581121)) (lf 62129856946281) (lf 116561319460880)) (node (node (lf 6509830161) (lf 1044940128319766570) (lf 6509830161) (lf 6509830161)) (lf 102157552558725185994768402) (lf 8255135803) (lf 954870335869190202)) (node (node (lf 2885984269) (lf 1098953083654012936) (lf 2885984269) (lf 2885984269)) (lf 68725987057755) (lf 17248821441) (lf 1008906378532012048))) (node (node (node (lf 11745222791) (lf 9298086860234290741312) (lf 11745222791) (lf 11745222791)) (node (lf 11511308769138242404392) (lf 891806189405683748) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 15638257863) (lf 3440993)) (node (node (lf 12550627467) (lf 1004400583371014164) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 7453367414664683094076) (lf 1728707) (lf 1728707)) (lf 16846315699) (lf 963877533110681628)) (node (node (lf 88859811120685952419553314) (lf 122608834625592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 64327135158341) (lf 114852675792889672658419804) (lf 963883583041880142)) (node (node (lf 25841409253391) (lf 765688905285795852) (lf 25841409253391) (lf 25841409253391)) (lf 139103053766813) (lf 3178789) (lf 1008922871206674448))))))
set_option maxRecDepth 524288 in
private def p18167 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e3a363c03d007e054a362c169171d1afe037801e8cf3156c33c46b78b820fb45e546b589aa082a31ac6350d0d04ae0ba812a822b00d408a46b1881a2dba334c52f0cd11abe16d8ba68847171c21146a988be2de2351c22517911a5e2078aa28d0b0bcc5cd4679881e2e3233bc14116d505be0b78b808c7f00bc5ba423b805e01620b9c17304750cae17a832a84d30b4c134418382e2060a0bfc17102fd06060b8818085170b44145420185aa08020bdc16f02f50d861678b4c85cf0b3c173430385e60c0a17bc2f706c10d7e17b835e879b103c1e6434988260d221e4c40f079118f631f863c8c6b18fc31a46218c7e18822fcc6850bf11976342865c8c9f1a1433b46378d0a193a303c6370c0d198e33c86628cb71a5c32d464d8d2e1932308c6970c21199635486648cd71aa4335464b8d52192a34ec6b70d6918be35b862e8d1b1afc34641398d7e04e2339c6bf0ce5199e35f86668caf1afc32b462d8d7e18b230dc6bf0c351a5634a869c8c4f1a5431346538d46194a312c6b10c491a2635786888cbf1abc32f459f8d8a167a361c6c90b3d1b06360859e8d7b1b1c2cf468f8d86167a346c6bd0b3d10d634684348d171a2c21a46898d1210d22fec68f086904e62fe813885230b44148428985a20a22146c2d105190a3e168828e8797103c1e543a188220e821d2c41107490e8e20883a2874f10441d3434788260d1a1a5c41306950ca617a8328864f0bd4193436385ee0d8a5e5c40d0845107e206841e88431034210430782c22f2a177c2f9060d05b60b682ee975b05d45d64bb582ee2ed25cac50117292dc61798b7096f7010c5bd4b8585a22e125c5c41717152da616e8b6896cf11b45b34b5d87fe2d72105c2dd0415084616e821086a3106c1a841cb82ee072a0e7c177039d07360bb81cc87a3105c1e8432f85fa0cba137c2db04dd09ce16d827284eb0b6c13a436d85fe0db2151c2d905450a7616c829c85370b6414d419182ea06420c9c175032507460bb81d086eb0bfc1ba436f85fe0dba189c2fb06250ec620c83b084db0b6c136427185b609c2127c179049d074e0bb81d2862b0bec18a431185f60c42186c2fb06190c3e17d830e86e70bfc1b942e985ae0ba21ecc41707b10f5620b83d487a7105c1e943d7882e0f5a5d5c2ff17552e860bb8ba0972f05945cb4b7385b62dca30fc61f0cdf1a14337461d8d5218725eccbd90a212f6e26a84e697b3191434f4bd782ca0bb25eac16905d92f4e2f9869e97a301fc03e801e979f1114009818e979b0b6c29b80cd04e12f2e20685cd08452f2611382290fed16462b283ff0b2119d60ac82a901de0432334c5c708222a8c1ae86730cea1afc35b867b0cd2108c09783a48bf718fc2fd4aa5845608b43dd4aa381e6157c1ae83ca946f2adc5518a3706fa2a92212c40d08490c1e0198306978f106420a83c0978b12042564bc389a2133c2294bc185b603341364bbf81ea007a5dec15b07d62eee20685c7084615145dcc67f0d4f1aa43534bb7881a056c1f5842282571744095848908a52ed617e84bd08a50a7e16c829e976704ec0a280e89763050c0a880e8975f2ea40b18145024d2eb602081909757105c20c836c8913122424285ba847b05cc11e4ba982c603a255bcab7147a0de451f4ab7870e0e0455b412b8ba204aa1b8c2ff06e117a633c85e8974f03341394ba585f611fc188418d82ea12040c642eb85ae05a416382ea85430b641504ba385b2159c1504ba1897a01a40e8420f85ba083a5cfc2d702ca0ba25cecb9d142e076c5104b9d83de075c50c4b5783da2d5a2efc4d909ae114a177c5df05dd2e6e23083028c8b19e432249f796da029a2f9c6790be517d631b85f493e727cc4fb837f13d92d6e2458b5a9733177c0b682ec972f0b242ea82ec965b15842e785ba8c2b1abc30a4aab9556119c2318b2c95572aa422f8aaa972b02741ba426785a6099a5c9c2fb008e020418a40d78832035c5c8c01f01ea054a2fbc67d0ac71adc2fb45618ac61584229418f82ea063a5adc17516b52e3e16b82ee971b03c41e64b8b8ad20d941ea4b898c761a0e3428682970f00d4049801e970b157c079828c97070b642b7812b899e16ea094c129027604aa5c0c45d02f52dfe2b385ba96fb17442c64b7b887a10dc1884b798af20e24289411580e6045408d815296ef0a540a94b75823a01ca2f1c5e30d3a144a5b9c53b01b209c206dc0e101b6054a5b8c46500560e2c18140a9870602340544b6f82b604e421185fd0d7e19ea5b6c6030be31a542f84b6b827e04f410785b304e52da626a820e939b27340f581e9139d27364e681f113b9154e0308072812b15342a985ba812702540498152841b0b7410645978836136c1a845958b2a16842cb4691819a03a2328c6af0ca118ae06781528bcf179c31546618bc619822f0c5e10d21182e30586b10c2d1956358860a84130b7410445e58bca19525b3c39b16c52d96502846d14191826357860896c70be41834b618d0217ae34b85ea81af034c06b801e81ab0354068801e96bf032c064801e85db0b5c1764b5d8aca03ec1ea4b5b809a06425acc62d0d7e1aca55fc1eb03d2075450c4a11957e07c45084b5783e22d560ec8aca96a708843bb86db04461cc2110c2210e82087c3744221844208dc3694b518b52169c5a7c0450092054a5a6c16105cd) (ReplayFast.packedGroup 6 0x181c0cb817a831b03940c641bb85b20b74639419b833220fa0c6c02d04a2095404e819b02f606ec3018627031a2104459837f05062642459c02d033605ec30186270506265a420c02d033620fe45e817a831b31dc2748239118e0634288419b804606640cd88ba837714fc1288c77087613a42218255013a22cc011817d05b226dc4e4899503760dfc2898841017a0aac41f48b3804605f445948c3804605f40db484185ae02f442048b3836e12b20c6c09d0472231c1bf898082df0274011819d031a00b4459825518ee13a40b786030d2a039418e88c3119231d41bf851091670634011848d013a05f416c82db118a2444466892f06fe246c27b824f0012004418e88d3116524be497831d116524be011848d02fa0b6416d802f125e246c27b824f0022234a497c09d122213ac0168023033a05bc30186950a22150c48048c5831a00b4011819d02de18143228b71005a008c0ce816f013a231463f8009002224bc18e88c2925f1234011817d11a706e402c48c58c0a191445fc381060522f648f8604831b2384011819d031a05bc014890518ca094463c418d8c0217844cf84e1004611dc0ce848d02fa16e42d482d7093a06344d18253131a25e427381b905c2210a0c6c54312f1008e01181eb031917a61df8358804717a4011833b1255217610b822b10b917a6467893f0bd2079449045e998da234a011c02311a631bc49e8317125d06364698c6d03aa25820a7c46b07322d8a029c08d014d008e16d88d305ba06340da814f028203a416d88d305ba06340ca81b5117a2624233898f004622fc641817b0c0a19141818385118a0cf44e64023917a262423382db11a60b740c68195004605ec4c48023131e22f423388d305b60b742408193007206340ca8c6f0c0a17a432289ab06320c0c1c289a9067a014a4d5cc8111a5263e16d88d305ba12040c9800516cd262646982db05ba12040c98005031a06d4637892f18f62d9c49548bd85b6234c16e8481032600145b388bc918f262412a8964917b22f44698c81125522f646982db05ba06340da88c7131e232412b88bc931f231c4698c6f063226b412b898e918f31f40fa82db11a60b740c681b518de231c18c89aa98fb0b6c63e88d2990700b401288b699030754636895698ff0b6416d809d049e13dc4de4c6b84b2097c235858b18d531f616e818d036a31bc4978c7b863222da029c053063202144714c6d85b20b6c16e81cd18da072a63cc95703ba263263bc2d905b6025c1274c759192150c45d4c7380c2074a638c2d905ba12f403481d298df0b6c16e848b009a064a636c441001e064a4a3c0430625247e322830291a7247c4a3891f18ca234a635c55109ea14a2634c029014d027616c82db013a1404127494783aa251a632c2d905ba319a141c2e10505313e632817a8c3f187c6274c6780c2072a5b6c02908df029c5b6817a85df11bc1cc82ee98cb14444a7c6950c05234e4a781f711a500de01b8b6298c711b41774c6185a215743464c5f94fa0c5c53f436b88860c441b54c5d82ee05d4105436b86d60ec262dc5dd0d8930462eb84a909cd13fe27f8c1098b315742c242498492027c27a825e982714bc2a2465b80f6304a2ccc0790cda199c32d867b069616646284c5782d20ba22b8c1030ae20f525b5c5c116d50a36077855d051931562e083df1795314e2e68c5182be1092627c533018e09a2601c2b90382300a626c3ed021d312e54d81ab13d531262ec8b8e81ab035400f824104e12e1e0308177170d311e5af80e8988b056c07883e117bf2f7c5e54c4383e207ac5064c4183e207ac5004a1f943e07a45464c3f957a07a45164c3d81b20ec261dc52f0a8d30e624c8320986f07c455d4c358bba2e3a5cfc2c5173d30ce16c80f902a50cb61dd8b62818303ec19683d68167101c06080b3003d2fe62e584c10ab60f7c2c24ba3818e2fe2258c2c3174512be25784370961062e03f818b041d30c601780728d7f136c35f4c2f89760742616c65b0d0102ce07a80b302492dae5e58b6b0b0530ae5e8820e87a70bfc17e83d28d7f020410740cb880e051406580c917c6030435f4bf98a66099a32ccbf90cb1309e5c785a30b4a309a614c03500e50316168862d02720a34062823904e130960c2820b041216cc61245e586960d2423a85e50651309e0c2820f184b05341394c23891601341894b7581022dd2610c4db06b1307e5b58bca97d7073c0e584bd17d53076335867e9837199c33d84249833033c1d84c0181de300260bc0f501ee007a600c2b118012e8e07c8ba2982b168c2d58592982713341a44c1189f616ea607c165181b17741764c0b8c761a0c21245e58bca17f2604c0ef0552043a603c67f0c960c82602c5d517a9300e0778c018aba0a3a315c4190c552ffe2468bda97fb19343404bfb816a02b400f4bf98cd60e9a060c071018204925fbc209041e135c0e84bf5829a03a25f9c07b06952fc62b883d897df0c2c29980c7074d2fb6066827097d7040c1eb4be981e6157c1474be78902063a5f2c0fb07ad0f362ad83cc97c7058c05c812497c3040c2b883d697bf17dc0874bdd88d612b25e4c0ef021d2e9e2fc810e97371314185834a971b0c2c1904b818d8e01625bcc4d504192dd626d820c96df156c1e54b6b8d3a19f20b6c2d702d92d3632285fc95471a3433d46c982ca)) (q (ReplayFast.packedGroup 6 0x139a051c6050be6028a247c11f185110c61068192885710ac218848f0922313a2f1c94f02f516c603081ce8387070c24e457d91b20f3c473450d93620f144dd44f78af21432277c1f703be258a1b7c419082e0e3c1b744b780d60cfa141c5450d4e1a3a054c4eb050602a223bcbb90a9111ce276851288df12d41e2832686df0dbc5d5800908762d8a219c4190836069a217c5e30c8510b620a84171056228c1f088a6879f105c20d8069097a0cba195c02b08dd0bce20c841703750a0e5e98512850306ec1ce41dd83ba105420d835884ff02dc20541dd8b6e169c27341c38d2a1a4a0ddc2ff1729069e021830e833b0f7c413419b82ea06e20c6c40d07d2142c2118bb90a8d06062e88b7e82ff10a41ac4173807606020b7c56507a1050607d83d8813b14ec61e40918caa180202dc02d007311a41814015807200540488469005a0ddc4634039802a024404e8905005200e40c688c48073259c482808b00520ddc4fb401581220274011801512ce23844828c650052022c4ab8039028207f402d4141804606644bc405b80b617fc0bd842d085608f4305817e80b7182430a816e807302744b3802304ca25e200ac14101220274011802d08d2016c46d88cd011605cc46b88dd04ca06640bd85ff0c12185411e843109d213bc0c188e9007200ec47182d905ba0ea41898371088200540e9417382e6237401182db05ba09940fe884c82e7022c234802d07020e1c1c588e911da23c427a88dd004609940cc817b0bfe182430a8651047a05cc219843102fe060c0e180390076238c1d4830f06da0d041e183cf0656239202dc02302fa16e42d482dd18ca066c02d88fd12a60e041c3896b12de25946358973033225c427381dc80b7066c0d3805b070e078448b405b8336069c0ce805b037607844e041bb834e11a4016884102f617fc30a825f004605f416d82dd0b1607f40dd89850372099441a41bb87160e04045802308d631ac45e89810a520994274823c80b7008c48a827f1236065c1bf891108d200b4011817b037617fc217847308f2194448483a9061a0c4c1a0801106de0f0c1e7890d00b60caa13fc12305b20b5c2c582cc837711a401682f3004605c4276817b0bfe1a2425b833712190676011819d08d200b40bd85ff0c12008c23b81bb0b7216a424684e7004605f416e898703bb06e40fe84e1107106ee011826503fa05fa0d3cc65004605f42dc85a905b623ec1c0838712b22574635895512be258427381b904ca0664270883c8337066c632895312aa008c16d82dd05ae099414141a58d4e18c20cdc1e1034a11a40168023033625920d2c02305b60b740fe884d04ca261a0a0c09d04b1024604e892b0122249a090c4650056026432383028133022c45d4091919e0504048812105b20b5c04c88f5070e13da04cc2d905ae047c166409183762494011826505b20b6c16b892904b2024449a82ff013206940ee8920834b00d4011817d05b60b5c0bb8061003e067c170883b00aa06da048c02304ca13bc048823d0c2e18940cf82e104fd04860dd89250046099416c82db05ae0694494825904b6069c28e893510d221c41bc82a91272048440d41a7924a09642be825a834b15d40d282570a3a069a0d2c1bb124a008c132894304be1194276850f0d42179c0728281034a22da0ddc53f034e249401182650376250c1c2833d127106ee49f83770afa24d41bc8939024216c412b89290c320a1c49081bb08721124294461985b20b6c16b886710d60adc40c45b18b1624a463281e3124115f649f83770b6216a40a4809909ea0dcc19e893907ae31c4490857d04ae164a2bec2d905b6095c494857d050e21aa0d3c37711ea0e041c58387126a250c49c81a70b1609620d3c4f5124a008c132817d05b60b742948c6b087224f40dd81a7124206e40fe883483bb0a1c1708866828307740a045ef878a0d8a0a0c925028223d4011826505b60b7416b80bd050721343ed821f10d90506492802304ca067c0a089350056022c16d80a70bda17bc30486150c4a08f413e843109da05fc4a1821f07221f6a0b7c17f086208f20a0c02b0116008c13284ef047a247c30c409d813a05bc49588cf126a0a0c4a1825504a623d4493892907023194490814100460b6416e82d703fa0b844278855102a0ac42928860828324a4632892102820524093892700460b7416b81fd05c20e5c42a428382de24ac14188cf116631dc47a802b05b20b6c1278089013a24d41bf846e917717d405348b3927e11240dd8921116623d412881e3125122ce04e893506fe13ac459869f0a2615d416c82d70af615e449484f79272048c166446f814e17c43218b70850705bc49581dd88c224fa0b7c16f08d20636231899e82df0274011816f031a0774016828311d22334046838108de2372141c8bb050602744db8381011a00b4011846f13090a0e27b802d004623245b882830c8d2326016809d117a231e18186470c0e00b4462c84102f522f61c08551137913de04e88bd06ee0e041c3838b137a26d423584f70a52162c4c881f5137122f6420883f805a20fa45dc90100460664016817b0c0a191404e891106060de419e8914916719145b84841832e008a0eec1dd11c111be0cc846e83bb31940ea8956831b05bc63b844904a20634470898d037607744ab418d804600b40c686a10507) (ReplayFast.packedGroup 6 0x107a26ec137069511c618e831b153d1156016830285330a640a94315926a20620b5c52708e100fe21f803e812310fc21e8c46807f00fc0b584390122136c55f8639124222ea048c03f11fa05ac0ca843908aa10dc26e81fb03d62afc0f488bb040a284c0dc846d144600b418a88c9144a05cc048817a862b10dc0dc846d14460d6421c84dd139a0c6451284290629255618c8a2492a700b40bd48db945a236c511494f884e0cfa49eca2d139e0c6c512416b869e05aa472c5c71271081e4fc8b2906322ce20b5c8fd032a00fc21e843b08aa16e42d685b703d6075431c84db11ca00bc02a893d06b20cec19e833302d60edc1eb80e501be0eec0a9836d040e2f4456b8ad1148e02241c08b6c91cb18e426d81d503d606f40db846d040a061c4f08ad11056239249ec02f00be2efc618493982be1094497cb61010d05ce23c817292430aec0e648e9880e2f8a472c31915a9044e34984ae82230444096811291b70c5c51248bb83ce129e0f581e914410d3e2d286c4807f1694362803e82ff0aec0e8403f894e00fc1a788fd10ba18e426d8205107206e4235835902fe236c07288e104be049414982cc90eb026c12f44a7807e0d3c47e802f087a10ec2dc85ad0b6e16cc31c84db117611b425381b51072239435788e902a6081c03e8bd11272248461880ad02460d6419983bb076e0f5c1b68ab7121222a4442827710e92426116822f0fdd22ee31c81b9040a242445d893d125d250e116822f0ff124f618b833b124124e654681db14f124d6149825e91fb169447dc6c50d45229e0d9819f14e90d3e47d85a50d8a10dc35181b7037a123423689cd069e229c18c893511f923ee21c8437127205b449e81b7037a11b41ac834f09b623ea49ec16d18421eea49cc439086e1a8c0db81bd08da0d3c49c88fb8b6223ea49cc437069e11b410288fa8c7318e4116822f04321f1248dc049032123ee47d8921063224ba486cabd1236277242ec85d121924d60f88b6488e30c14238492192422aa2497ca7f03b62aba495c865042e204a488c05f122124a64928aa8924f229c4518317119a24960f88a04914f281c421c1f1155d1eee3dd822f043208a43db46a390861a8c11688a69243076c53e491f8b8e11da484c9091579063e026818e92370c74554491798be2a02482c8fb120a076c540831b14fd243654181d9141d24260ed8a8091cf01f447348fb93ba076c4e9485d83e2076c4ff418d8a62063241cc14711f608223ddc8390f76084c3e84839842e089c41c43af80960ebc189463990ba1fdc10a87d0862b18e418a484390861a8c3dd431589b616e42db83151726003c48648e18b5a1694470463989b616e42db83af1056003c03f890885cf0b9c31c86a70a91233655e88cd155d245614988189223045c039490d809624265fb8b7704110d3e1a7804d0621241655e88c513b9234e46989de91fb23f4554490186162e341d386670c9123f60db89dd06322abc1a7804d17491ab62d285b30a42129c2aa461b971a09a65fe8424825f1a94356861b0c7a09a409782e691f70a540338bf691eb0a540e848f18c7a0b9a476c16108ed23a60a68b5f11cf018410448e5827e04742a9820891c70c2c1d348e188021632270c16109c1237618d831d162921261838b8906c113862e68c0b06c1025e19e858c807f10f421c85ad0b4a138404b81ef03b622f454c8a8514f611ac030858f039e081410388dd007e07bc0ed8a7b087222f403081cf040a29cc0cf846b153a16b42d2858f109123765ea822d045e13043fd447788ee109246dc42706b123660c286ae91af1a0c20f48d386322ac2467c5310a91212642485790f7d22de5a68b709167010c5d248438456089c42147bf867a2a5a3d7c0f9053d025e270843d08722a6c45987af03ae22f45418061039e081c102803f836e00bc2dc85b704c2096c04b801f007e04523d7c4e1153622cc54682e10b4a2f542d6858f03ae2a0c3df8a77033e1ebc42148b388d62af23d7c5a5045222dc3d744e1887216942468bd5116613840f781db117a2a1453d80610366073c10281b9154a210a459c5a517aa123421c8a9b117a2a340eb81b305c22a0c03081cf040a06e445948cd862e2aa2464c0430621231e1a7882a918b0c6c55748bd917a07bc0f68a0e917b280c0f88a9a91770d3c5bd47bf887210dc45d47af845e1efc15c87ae8133026432348bb840a063c00781ce916f2a945eb88b39086229e11787b88747031c1d1442b805a10aa27bc45f09ed06362df818c9147310c61f413d82b63132065c13d0195206e0ad881a8cab0f8432a45ef86fa17ba0c0c2d90301009e013830290e305a40744423881a108a434c1b510d10a36158828c81830ff406046b782b61ada1b0c5cd06c10bae2ea82ea90db105c5ae486b801600345e140a9870602a2434c46b0aa22f12433c06100ba0832426cbcb185a0d2a420c0fb07a920f62d985ad0a062f0a41dc445087a12aa41ac04b061d0dae0a2813d0249034e00880d306d520ae2418310904f011c0a9481b87c22f2a40cc06103a11a4e2ec86c48cab03c4312410d82b60432318c15f18a918960ad810e8c3f056460446198b8e30ea054c029015108f6276823c8bdf02342f746178cbe0bda305c08d011625b2300c08d16d917fe46881091275179e2e38c448747187c1d14491891a))) (q (q (ReplayFast.packedGroup 6 0x8e4282883d01fe1f542ad87b70f9a0d943e440ff8a0a238204bc4d509a6130c07f84d30986085c3f687d912e21fc203dc4d50b4a1b1401f85b90b5a16dc2d980970fa601ec357818d069204aa0c6c5b30b7216b42db8217042a1b6c095c243025501ee26784d109aa1694362803f00f60c8c1a4818d04560a2c368845312de1f0c15384e0831b169436284d500f60d2426784d1007e1cb4229896f109e1354425853105a60c8c3e284d310a601e42e3840d098616cc62880ff0cf6033c32b868d0696157c184885906d20ec203dc4cf09a213542d286c5007e085c10a89630db21b6c3ec845312de1f8c29884d30fda01ec26884cf0db61b6422985c7081a0b542d684c30b6625c43f880cf07661fbc1ff86bd0abe1fcc43683690f660ec40ad83eb042503fe3e288530a06212a076c1eb1595025e26784d109aa1694362803f0b661f4c1008349012e090c1378452812f169436284d50fa608041918423007e135426884cf0b4a1b141a484e30336114c46782a509d20a843e985c709a6130c07f818d05161f14429872f0e5621844258815012e21540af806d18a201e41f685310bee2dac5de85e70cf603b42ac84930cae179207fc03f09aa0a8426985a50d8a0ecc4ca80ff0516091a07fc0bd007e135415085a50d8a0d2426784d109a603fc0bb845307662654123822b0faa24843d842478b8e1f14429884b102a215c42c807905a61ac207fc03f09aa0a842d68247054603fc5d98c3112ad108e2d286c509aa00fc3e9820106920c8c26784d10986268c21180bd09c6066c22985170a02058c0cd80bd09a2135406580e90c2301540c981b88a030b345ab825d173a140419e833b0739140e28188568847171c206818d05161f14430884b109e21540af853118c20fa433d8422831b18441158161031918463e28861109626a442a459f82c602dc5d7812700ae015407a80f7003e05e412c43498e6208ac3694247899e134401f8179048e114c43589aa831b1f543e0818d0f910c8e3e7822b01a90a2e11582770f81080626784d109aa134c01f85ad098616cc16a8217042a1b6c06a87fb0db21fb4229840d0b8e01ec12187d90a6208043d989b50fc61adc33f867b0cd6195c34683490ab60c8c3f9810307b20d6c1b4895f0fe1080629884d30fda01ec2e3840d09a2133c36c86db08a60b5426a85ad0986249c15087e3038215742cf86c10c2218bc100828b051e099409680f3031a1fcc35687ee8d63031c358485f980603bc42f863303e22e9a4dac3ed1806217c31981f10bf223f242fc2b918062d6462c47d3936a1f4c115885e936b085c10a87f8932b040c4ca46b187c203c435849ad9466076c52045f787da17dc09e49ab803201cc4ab49a982be06324d1c4b90399267e007807f17ed249e15787af0fc5236e49381e911b5265e0f581e913f926561fb8b8a9323076c53d498f9882287a4c6c1eb03aa291a3d7c2bf048e1eba356c3f90d591dd64c686e704561dd24c6c22d045e1b624c4c9890eee08ac3744989845a08bc36d4987861610946168bf2930b02bc0744981858a2e624b7c2c1119f133c2d68247119d21b61b4886c854303e415f82a0919f0a8414e80ff039d0a8626785ad053e0a840bc8247039e00645e1484d819e0f02137c17502f209ba420c4b90b6111ee23d84aa8f6f16fc28585468d5b0d94420467796be2e4230ec0c711c50d3e353834f0a0a30ea28fc5a50b66147a280c17905fe14042294613984e061433b460f8cba2e6a2a0c277119d148e1f883d08a3f14542aa434f8a66031c2d685b30cd618741a7424384862fb228ccaad06322a9a281c0790cb10d3e1d28ba306b608e428142138612213204bc96f10c100fe109822b012e0d3c01f84d506ae258a109c03f09aa0d3c04b835701ab258c10b885a812f0d3c01f84d501aa084c10a822b012e0d3c01f84d50f6e1ab43e94213812e0d3c01f84d309aa1edc2528213042e1ab43fc42138b4a130c2d9885f10a61f140af80790aaa146428f83b910c2215442b85c107d20c2c4264097869e00fc26a809701ab089c109409781aa058410a822b0b8e10341a7803f09aa10e421b85ad0b4a130c2d987b7094a06f40dc805503262fb42128239047e19ec33e81cd0f861a7415384e10a821f54291809710b91506316855d18c20a2c2a081db0b0103562e3834f007e134c26a843f087a10dc26185b30f6e12944c082170fda06f403d81b900aa015c0be819301aa2fb411c823f0fc6070410086130c1e1a0c3178425083e04b40aa815b07b60a243d982a5016e03dc0934981894a171c21c84370f8a214c0de80790372013c02a819312722fb4035823f12c9196e155855d0a16160a1ffc6830cba107c5db865b07ba1ecc19183ff0fe525e6041815292b32564210497380ca073a4b8c07b0cb3031c32c496f90be142c42a496b856a13824b3cc1f18b1196618585330cb125960e6885d957e21724b1c7f5106f08543e743ff87fe2f923dcc5c70849089641b87b70427089410987c48f6f20dc3db82150f7120de113822b042e20da4b0c23f16e509d606c827492bf031c1d248e791ce2fda4aec5a50b6615522fbc5f7179525662fb862492af255c50081d51429255e0f481d914f1196632c834a92430fb415b884891fb056c1568bc890df1f84115886e9177172c21245278b96) (ReplayFast.packedGroup 6 0x1f1e24a85448f7b11fc4a347af887e114429440fd81fa007a081c10317e115b61fd83d08ad315a42b684528a7311f429c84528e5f198c34f466f80c2007a194c4b50651173e02685ce8b3f128c24f84528a6b14d42aa4519969e064a238c59f08e214622e7c48b0621167e4ed89d7062e27622c8c297185d111e26a8b69088e082a2bfc441087212b22b0c30b113913f6185882489f313f427c85ba89eb2964592837d1641111e03e81d087472e9423f8243009a2da21b6cb59051d0dae2df855d18020da65ac858286b713cc27885ba856f156c1f1857e817f02c405f8bd0821b0adc086428b8b9e14742c8419b8bb21b220b3c53711b104a62e58c50808f011c0b38403016e04941ab83bf02520dac16283650336015c351419b80e21a8c02a8c17088e10fc255819a81ef0da457840b59846083c26d828a815b02d405682dd17a2054c07b8bfa8643317400f8bd10082083a124c8450f7a08dc4234211832e06a456240a382ea0842048cb3f16920f145a3407185fa0be419f406f8052028c0bd4047816e011c19d8320808f15840b683bf00de01c41ab8167082a011c0a387c6808f13d41ab84030ac20efc1dd836d008e09241a9816d076e01bc0388167024e024421e843f16be167c12981bd045a06e402a8811100e18e40be8185003e0c2c3f0809f04ee0d6c1d1459f845a1ff2048c249024e0b2c048852901be0154060c44f018113d6115804686db11ac41d84ab088614a4165859e808f0d5c2b083bf04920cec023424981ca06f40db846b0f5d0806337865d040103062288249003d011e3e5832102da0eec1db806f08060d5c0b384150e5e222c31c8353008e21f418588151622297c1c08333165e2cd427a81db06da0304569481580de205452983790666297453084f503b60db452280c181822f840e8481580de0df41c38b0f066613d458a836d03b603045f081d115991f2627a836c8e5f05b41df87c9092a1cba3e4c3570d811cbe19085050b8a1f243974091837a02440db87af890212aa3bac44309550c862b0816d077e100c1ab87cb103a1dd436087c90fee1b6c19084950b3e1cbc165850b0ff51dd640e83570ac205b420187cb077e01ec1db806f00e2059c20a8775131208b431c87af16be167c4088807010203a416581a70ffa2054409481d8456207240ac50b0616205240ec3570ac205b420187cb077e01ec1db806f00e2059c20a86c10eea262431c87af045e2d7c2cf8081111621f407482cb034e0c2c44d850b102b2cdc5318387162d1f2e0b683bb06ae1cae3e5822b0e551f2e3e587ee8f9b08ac40847cb845a20023e4c0750ac205b41df806f00e20d5c0b384150f8f01ec3d7c775131218e45af82dd041e054c0c38bbe8e5f05b41db822f0fe2304c355865d17360d4c3f6472b92122212336c66d16551b064a188988d6314a412f46018a5e238a2b0c35713021a8a023c28b18460c3441a830f0882011c61981d1042102ae25084a50ac1029623483810c010006055800101491ab661a813f16d11a961f583dd103d02a623380a88cd30f74334446188d21182173c5c505cd034e29c80d2831f122c0c740c18ada0302280c1f90a0119663cb879d06ba1e3a0fcc65903f2078c0fa89fe8cb3196450181e1142d19660fb86588d1f010c4154671910620741f088808cdb2d1c1c08a6e8ccf1d9c154870483e707cc50c465983ca07e453d46379492293c1bf8a4a88c3118422d8abc88bb11742318469165118be317838b07022bda317cae907062b8a310c4eb0a2518760ad89588c2330641e045e7840a06322f2c4eb0a1d16de5028319140d1566231817a8a2f09642c5825e8a072134074450196aa288226eca6506fe295a086c0f107c20432268c6370c6512e605c83c08307142c1f48b6a807700ec0c144938dca1cf410f87728907109c5a5447b82c2109223bc6110379108e4978bca87ff171c297847686d3279c18c8ae886cb02dc5d442a18a6209dc150434f8a0a15121a4c15f123d0c8e2e488ec864317242e287f6863f0fb44b3426984d20c82173c5c70b92224a150c5c905cd0a2e241830c84df03c4077887884cf2c9c5a48317166d084e24a89f516660c64591405f80be01740a9407b80f6169410984d511f5091e00280070105090e0238310842701ec2d286c504490806297830b09ba0e9a0c6c4b9039d04c648281d503d62b6c56a831b13c104ae033815280f701ec100822d045620442d985a50d8a18e446c87e10a6209dc2e484db0ffa04c401f87751312177c2d684c3031a0edc0958806840316943628201128616cc03d863911b208bc3ec85310b8a136c3f6813109b200fc23d83b7092a1fc4186830b0c3a19b433383bb084e1934352890916660c7c1c28544840304c42d9807b0b4a1b1431c88d910de1fdc31c84db10fa01e426183b70cb2222a0c6c2b3054e1ed43d787e682631694362807b184218e2095c6590c3a04c4478867081ff0fac424409796be261400f407b8b4a1b1401f85b309aa1344267807b0fa6025c137812b042a03fa095c03f099e13442d9826f09aa04ac07fc34901fd04ae2d9826f099e134401f82170db603fe1218452812f0edc26a85a50d8a133c26884d30986025c167822b042a0a2c2e487c106921f1c36887cb0a62114c20980c70c3a0d3c33886670d1e188435282671876)) (q (ReplayFast.packedGroup 6 0x14617c82ff00a21c4460880b917b61de41ce848d0b8e1ee41d985050cfe1dbc3538c12810f057c03c84210d0217ac04381ef009e0b2c148440781f61dc403582330ed6057c03c82f905fe17041ef855b0846013c028871118221de420381ef05222dac0c1811f0a0a0e743b6440785f20bec59a8319164907b61ed82330ed61b6c21983570ee6057c03c844308120ff4203877b0ee21db42e08c550ab619fc32584970846121c3bc81ed0305125e22184330db6125c0288c110e21125e204877b06ae1dcc36d815f07fa1dc462a867d0d3a156c2e084070eda1de4285818303de0ada221c3db0885121e119876b0bae2f6c2468b8d07721dba221c6f904661dac36d843306ae1dcc0af807900320be400682fb05fa0bfc039806d088630443bc85c712722f2c33e856311fa1d6c08187710caa07bc4aa8a2288871b6c113871088671b6c117877687eb0fd407d43c7856231621c1c2fd05fe15942b6430987fa03ea119c4db04650b9e185859917dd08ce17d82fd01020d4210dc2f905fe2b94579837f15f105260a4823104361b4a0a4c6cf043e1c2a093c35704d60b9c1848327024e0f040a48233016e2eba119c013001a08cc254805884670be417d826701ca078e17c82ff07862c7c1c18a568293175c40380fb089e006422582f9016e08cc0a480f90aa2152c2b985bb09aa06341e18b01159e078c59243c385f60bfc1e18317165e0e0452f43c396860e045344127864e0ee4093425d85f60bf42698350824f113c21e852905f60bfc04e801d02c602dc09380f9049e09721b4c327061203ec227843d05f60bfc3cd87730f4e0da43ca809d0eaa0ee429487a504ee142c57c436985f60bfc1ae8b2f06160d543c143278ba2164c60a85ad0b2a139c17d82ff10290c2607d83090f360f8c3d386e5172e08ac3b9430981f60fa41ee87a10dc608ac5cb877085cf0d5c13582fd05fe1c0c17383e907ba1c240b7870085cf09ac17383570e061b340af84210d0217ac227843d05f60bfc1848b05165e0dfc1c08b3714be1f2c07182ed15da0b8437c430986aa1bec03c870302be0be417e8319096e021a173c3570e061b340af84210cf60be417d82fd05fe2c7c5888b19133a0b9c1aa86fa85cf1c0c20682fb05fa0bfc18583430dfe02741dc86f50e0e18442e385310b561a341e883c70e0103ee07d83d285330be417d8b2313da0c6c588429185f20bec5808b05063227a2144c6db042e1cc213ec22b042a1b4a135c2350df9098e17d82fd098613141a8877c846b08d43b6824984561b7a11acc0f03031b7c117878e80ef0bec17e807700f20602119c163016e049a0c7c74f013a1e220c0c77d0b2e1cda058c4370886127c41240318162049a010c88b01b20ee44458021090e1f844648b5b0d7d008601083550866222c010888100860c442e784370882110c223818100860164018888b01b20084440818f076614a449a8260834f058c619418f8d6a063c106417f8556060a06ccc230d7e069a010c02108fe251c1dc84ae80431a8c021888b02fe1afc0408c2316b61f845ba8059006600c40178021000e2fb4120896104c60d0406c82dd05be05a462b862b075207445d082c50966115c08283c3131e09f431186290c4e19443228603064e05ec5508ab3117e28ea0bfc88b00860c442e7882b0882068c105807d0d4605fc62b41ad880a0e720d1c6bf1056083a075c23f1069036644581a30b9e2dd40df8c2316b603643f0818f02ea0b742198043009e0c2417d80e507720edc07383a907662fb40a9823904d603ac04d8067003e00cc0d6824905ce08cc1448800846703ac1198235092e1f8c3fa887d1872056c32487b30c5a03ec148855f0fe50a26173829911261fdc13d849b149a2b9c1c08af4835b08e41d983b70772013c3628c5705d616f415284d109320da40d688af1162142c129849b0cd906b60d682890c661a0c62841ad82be06b443d4369901620443f388130512157428583e906d1126611c82350a4e203440782530932142c3364527854a30e4324864d0c5a1a04144852707d21faa268c801046a1f9461c84d10511200645288011152224e0af81ac91171eec62d822486e713e41b94885894e22f23f0c4870a76251a134c3eb0fc106b624d8268834706b445381a29103134c347446180be25e222ec5a3171d0a664058231112509ae135829888af11742308aa908ae2a9a3e6c8671861092612487cd046a08cc3fc47cd902208c444c46c18d82250c3e6466f82ee010c17d802f0cdd0846232845b15f5068e0d68a7103462a2a0d6c1ad042121f660388ba8f73057c3dc48798ba22f6a437c2d30a621af2436c0cd123521ae15281e7117909d629d827490c305a4348434d869a173a42cc185041d215629b86ae909f162c19f484d98362fba21dc443087612b2423c2bb17a9174e27f824e827b18b41f680ef18020ac462c81e502790b0e2b385d30586164a422c5d917a918de2ee8bd48257072c032812a8c5f18bc31b483d888210e425540a382ee028a41ac53704e109b6120826c904b2f0c273481f8aa22f7240ec4cd12e1201e403893a8203106420d8100902b154430845e388ce178c310480783d6270a1b1c4eb06c51ff62ee84e6831f063c04085ce89b30b7426c85ba8fc3056c5ef410188fe0c3207ec10101f91f2e2eb85d10a51) (ReplayFast.packedGroup 6 0xbe417e833f00d6187c0f64235846a1b7c164840483b306b40ec840905960c9a0ecc3dd053219a42e383550abe103c2e882d105f60bfc0ec84330df61bfc04e86f5060e014437984cd072d0c1e2e383070cfe19ec353868d0a82130c24841d987ba03cc2af829907e619ec33e862d0ac614b402882a90c3e0764147452d87ba0a6433482eb02de0aa442482770c4e087c1144525853206b417d82ff0a4a1e3c3d1879d0cd20f743cb809d0eae07b413b82a71091149611681ec831f14bc298818e872f1a341cb44ad898a13343a0449b85f60bfc29785310c490a6624d87a9095a0a6402844ad8e8a126c3d482230dd5126e3758c5b080b08ac0b743f98a56184214cc2370dd5078e17c82fb05fe099c0f180e513e60a6418e8319090d087605e839c835b06b410e41378cf6195c33f866b026d06b617c82ff0a4a02f40d641378c020c2c09b834687e7171c40d42e985f60bfc29783f284c30bf417f868d18c2156c2fb421d8776172c10e826105d209f415a844b045608b437486eb09c209dc36a8185178208fc22343c787f20d5436e42e984c2172c0b7816905d210140b78c5b00a20a9416282bb0b820f1c38287410ece0fb442f43c7917619f434e85c109820864379872907da0f1a202c16f18b601440ad8c57058a1bcc1ffc2190e0909863768261057301440b7874918b609e611187aa84c308ac376421d843a1eb41d987990a5e172c39080bd093609e438482b904f605bc0b4826087f313344c342b982b60ffa13cc0bd07661e64297816304c31c8424d8013001a1bb402c83490d2209e43ac421d8b960ecc05e826102c60fe410e87170e3e1c64297855b05710fde1198148872f19ec20f42b98b821034009800d05f60bf402c86cf0d223144386867b05a60b9c3468713098608ac1a8816f029a21c210ec21d057205bc11886ea85730b7c36482c50bba0e5a10ec43d088a126c25682b904f609e4028816f179e1b242d185dd0d5e1d5c10e87248573041c05e8377173e0ae40b743238a621d4215cc16105fe2bd4526808d00020c8c1ff85ed0a5a185a130c5cb04c21bbc38383b30dfe0ae424d816104f60ffa15cc6ef00a205bc3798169043a30d43824261857209821cbc585043a1ea2130c0bd0766172c1cb83ed0b82056c5e5867b0c5a19fc35383f7080a1c64130879e880b0fb42e0815b179619f434e840518890fde17c82ff07ee0e72130c7930a5e126c2a4827b04be09840b7823905760a343b1439787da17040ad8bcb0cfe1a9c17e82ff0a0a0e5c5b585570ab60f443c9879f0e32126c60945cb8c661e8c2e580510bd518ce62d852702dd18c61fd86130b86125414143f987f203ea24bc49702dd0fee17d82ff0a5e14c41fd461985f60bfc3a6809d0efd08a617d82ff0451151e2e382fb05fe151c30c83f38a620fca314c4950ead189e17d82ff0e4a027439c443385f60bfc2978531086518963c9809d0ea5188e18b85448c270b3c16a80510e7917de3cd81030ec917ae39e82230dc9172e11b86e48b871314263878304661cf22dec237044601440b786930e89164e37082370446164a2cac4090e05164e02887388b0b01440b788450e8915ce26387848adb1d8408187928acb156c2e185828a4f08ac372451b80a21cda27ac3570f551346349816e896f17042fb42e1854a0b84422816e88871c5c1858712807711e401d43f38eb202743cc428985a60b5439241ed85d605be0288288827b117414982e881e30fcc0b7405180a2110c07881ed0279100e09f8c3483db177426a80190896211c0f68c34827b04f45cf822f0e0907b609f81ec81e30144221840301e111760b480cd08ba09c2208c40d0822104c3c183b70efd12ce17d82ff0f321b142d183b0855b1c3c081871881e3316c09e81070032003403983db045e01b417e82ff0f560ae4078879d02060ab2078c15701e2043c2b1867d0c6205b43d1440385d601421fdc755013a1e5209ec13d0dca0fec20186cc87f70064006810700e62e6415d82ad8032112c156413d973e0064225800d00e604f4156c1d110b904f609e86e90bba0ab433e8bd5173e1b3415e86b70dd90ab65cf86cd027a1ba415682ff05fa040c37180f107b6158c34e862507f61bb42e084058ab607c42c243fb857a3012156c2a50c6d04f65cf86cd02b60f6c2e58bcb0cf619f4339869d027a1bac2ec82ad0dae0fec1528bd487f70bfc17e81030dc62fe437682bd10890ab62e583db055a12cc37683fb080a1b8c36f869707721b82259c4c118b108a636a809d0dc104f625986d705a2172c1ed8b9f0d9a056c11986dd179619f434e85630d0619ec262841304521b3c30986d5027a14c437686bd07f6157c37144b38b960f6c5cf86cd02b608cc36e8bcb0d06131420984b304521b3c309886f0da912ce17f82fd02061b8c2ad82eb0dd912662e3841e892f059461a448785f20bec17f8b3316260de4598444380a22e7c038c019001a01cc03844338dea027437f44078b420bb20f6c1d1041905be17e82ff02dd021e04383ef07da1e32043c6fd07d21c0a028c05109aa10ca028c43306ae1dcc17e82f903da1b6c119876b067e01ac00c800d05fe01cc08380fb0ee2101c3bd80510eda049c1ee811f010e13d453580b987022d12028c5d100d608cc3b5807905f20bfc02888e50ef2146c2ca811f0739)))) (q (q (q (ReplayFast.packedGroup 6 0xbf400e875f02061e2c3c683df093219ec32b8673079a04d41a3855b0792023c20785bf031e03ec34684cb099219fc35386cb05e2009c28485070bfa198c09b82f6804f0a640d687910b7e063c3114025835a1e3407986fd05321e4417f82fd003a1d7c081878b07be126420785bf0cf6156c0c780fb0d1a133439b8051057e132c264867d0d3a1b2c227843d0a520bc417d8343068a043c0868201053216fc0d686cb05e2142428386890c820c0c013802512721b7a087c2f905f62c5c57e857b1629043608682b50ac904362848507116d03ce0d682ff05fa00743af81030f16103c14c87910b7e1e341ef84990cf6156c0c780fb0d1a19f42b18673089e10f429481070cf2102c07940fb859e0b5428d40f3835a0bfc17e801d0ebe040c3c5832507be1b2c14c82f105f20bec2658343099a2c4459b87370a12141c0288689021a19045b8408785fa109c59e4077839e12c200ec077008e007203bc01d00ee021c0b786cd046e0d5c382408780ee0b7c02886f306ae0ffa00ec01d00ee0a640878703035a1bf428580870b7e157407982af0306160c096836c81e701dc14c810f0e0606b437e816100a20704379401d821e06b409480fb003a1e343cd83e301e5007609480fb021e01dc14c81ad003a09ac3c583df02ae1d3c0a082c502dd007614c810f0b7e1574227843d035a05742948285003a0064225850b07d205840ab8051049e074c56e8ad9050e05fa094c3db0532043c2df855d05a206b40ab81df031e1e343a7840d0251077e1ed83fd02220a6408782fb05fe03cc0ef852b1831077e1ed81df081a16fc2ae82d1072d077e0b0816f00a2142c1ed85bf0aba0bec17e82ff0986077c0f18351029a107c1d8867d0b461a742c182a517ad078e25685730e65077e0b0816f02ca0f6c2ae81df054a30320efc50b0b7e05fe2c188d70d7505862ae816102fd05061558277109103ce08782990a161574227843d035a057429482f905f60fec3cd840f01e605041e583cd03be1e8c1aa878303c60d0c58b8381040302dc53141e38b7e1574168868d0d66196c24b41df8a1616fc318414187f6142c2df855d05a219cc32786b30d7a196c2c185c302de0a9431b87a2825304a43be88d70c761af4266873700a20aac0a0412984660d5439b86df0f1e04a42638aa282af0bec17f8145813a04460d683c0821f01dc0ae8299035a0bec17f87910e12043c04e8799008e1e9c33483090f41043e0ae80770e12055c0a2815d00ee1c24087829905d206b43c882d1081a171c0ef87a107ba126433d868d03c61e1c119811083c713343a482a700a105160ae80770e120c240a241df82ba01dc1848708828b057403b8709028a055e02387a6828b05743d0840f0eb201dc384810f05320ba40d6879105a2171c1ee84990cf61a1c34681110c7a01440a0c27706c104460ab8748821f0bf417f85570abe05043d04077835a0574168829905fa0bfc03b8791021e04443d385c702b62f2c33d86870c7a077c2ab855f0f420f640a281e302de12cc1cf83c083c70a640ae807702221e9c0ad85c705a206b43c8810f17961a1c31e82ff05f60aa41b082770eb202741e041df8c5a171c20682e901de0b4434681570e920144154836104ee0a3c13d8759037e30943904157899a131c3c383550f55044614c815d00ee055c08885c509e9055e17e82ff0aae157c29187a08223057403b811106a61e1a088c15d00ee13d40ae80770dda104c14c815d00ee0ba416884c50d7a197403c83b717361e62087c2e905f60bf417f83db07ca0fac3d087a707a60f441a98357028a16ac2ab87870f560ec420984c50b8a1e6410086bc80ef041c1688299035a0bec17e82ff0aba16fc08783db010e0f9c1f783570f16063c36f878f07a60f441a98145028e16ac3be807704c60ec420986bd0c1e1e22087c111035a043c0ab86de821f077c2088111035a1df40c782990b7e043c39b81ad02220924028410f8562157407782d105f20bf426686c30d7a17ec341810f179601ac4a7878c83bf04440d681d984660d5439b86df04461e3a088c1ad089e10f40ae852905320444158850b0b7e15742c186b30c5a0a3411c825e822306b4227843d02ba14a42ae82990b7e0ac4285836b0b061aec2fc86b90cca02841c6811101ca0bec0ef88d282bb0e0c0d6815d06ae06040ae81d9042610041ab83b707ca20ec0f182eb02de0aa418383c304ae03941484307853206b417c82ff163e2c8c24a86588427084c0ae8299035a10041ab883b060e011c37e87050dfe12541858486860f0edc0ae421382ba084c1a982c9808e1bea109c1d902ba0a640d682f905f60b243be83e508020d5c3c2883b092a084c59180e507850b261a9815c846b0d743bf418f853206b417d82ff031d076614c81d90f3a06b43c5815d08020d4c41d8781092a121c18583b70f2507661ab815d82ba1b8c1158051042e1cea0aec525050a06b400e801300320d540ae805102de020c16b8b97020a0f040b4862a82bb076437285d1053206b417c82fb05fa0bfc0ae8235067e165415483c10c2202742d9875509220a8211ac2df035a1e3419e823505960da211ac019001a01ca0ecc1ad03b208d41648299035a1bf41f9867d0ac619ec31683e103da0aa433a8b85014208e428b42c9853206b40ec82350dfa0fcc33e856307c2) (ReplayFast.packedGroup 6 0x21540478bcf04660ef41df8bcd019a009417d82ff013a009c17c80e5018a03ac12a80f7012203c63c686fd0ebe0aa4270409180f20dfc04840c581ca03341b24091804e0be417d8ae113c62a1c0d58442811f0074012816704f901de03b82fb05fe02740478027003a0be417d82ff077a03943c786590c5e2bac5718551062e2bd2047c01d05fa0bfc0818767077e1e8c04382a505560aa43d5828b0e09021e01384e080ef033400e8027077e0ef43d1878f06ca01dc07f870480f3009c17c82fb05fe2bac571831913c901de066801d01d60d943334027803a1344043802700ee08cc20882e505c6007417082fd05fe08c438983b9077e0ef403c84430e2e1c6c38a859905ce1094386867b0a6e195c1a5859d0b360e9c1d0813306ba03141564087803a009c03b823305ca0b8c36786dd07720efc0d981b10dc2186c3724027804e01c61df801c804f01dc11982e505c6007429f8087004e16f43c283b902ce01c2013c233003a1b7437286e90772059c45d86e1004e1b52043c077003a175c2548bda80ef0b7c00e8221029201dc36983b9077e1ce42498c530cf6195c1aa873300f20c2c1a584c3182101de11082e505c6007410f83b9077e1b841e386e480e31d5c3d1884d0f2d009e60e8bee804b134400ec01d020e00940d68409004e0b2c0934027804e009400c844b06b208cc03b80f2803b01c43668025004e1c0c00e86f7035a023c14c87b90cfe1a9c17d82ff010e1842047c2bd0809021e2d985a3004a007437b85670532009c38185c70866163c2828545091a1254273870480e3009c0d683c1004e0094038835904660bac5a9407180e20bec17f80cf076216ac2d985a30a5602741cf802503da0094043858f054a0a64013852709c208ac13b8228810f0f6c282849102b20a642e480270a8a1aac34184990eaa0acc1504027876e009c043802501e20a640d682ff06a610041ab877d05921e043c2883b07ca12545a14087804e009407881ad06a61df411a8780804f009407881ad004e10041ab86591076060414c8495090e0c2c2c94027804a007414c81ad00320034013830b0f1204a43b0840106ae1b84161883b0f2e1bfc039849507ca01b4514402785fe0bec2138b2f004a03c414c81ad06ae011c41d8b31092a1e3c3ce83e50e09009600e829905f60bf417f8025004e023c04387690f4e040c3d080910f320d741ab87ab107612541858b308123021c04783b70f4d021e012801d021a021c1f7809101f60434043802507de011c38040fb8532113c21e81ad0a520094285810d07c603ec241410d81f6009414c850b0b7e023c0138413089e10f40d68529003a0bec17e82ff0eca184c1fd81030f360adc59d86b304c20d0c5a040fb811e009400e82fd05fe021c1f185f7010e00941f1857707de0a6428585bf004e104c227843d035a14a400e83571076024424d879d098a12544e3828281230bf417f810307ea1bda043c0fb089e10f40d68529004a0a64285810d0222021c013810f068616fc20983b7025a156c2c180910d661a342978322825b009c00e830b02530bf417f856c81230434227843d035a14a401282990a1604440438027021e0d0c2df84130b061acc048868c8223109c4e24091876e0242087c2fb084e2cda086c0250532142c2df808f004e104c00e82fd05fe1d9430983fb02061e6c2ad85830d721acc35382610f6e133439e805104ee09ec3aa871b047e06145e040fb81f60a9408682b502dd043617f81ad05f605a417685a30c2103ee01282990a16109c227843d035a14a417c82fb06ae20ec133408f85f60bfc047809d083a0442048c01d053214ac2978761047e2fb2047c299004a03ec1f484990cfe1a9c00e808f0e9614c43db827700a205bc3948c5b04321d9a047c299004a03ec1f484990cfe1a9c047853101221eda047c2ff05fa040c14c802501f60fa424c867d0d3a023c2e387530ab6160c08682b500a104360d682990b8e03ec01283e90932156c341841d004e104c17d82ff05121c9426683f90d7903ee0478299004a0bfc17e801d0ed2040c3d083dd093219fc3538547083a0bec04881450eb1024613b816f0576315a047c299004a142c17f82fd003a1da408187a107ba06b420e844f087a14a417c82fb0dda044404e8759011e150c10d827f0c5d023e174834904ee0ae2013c0250532009c28580fb0f0d009e013808f0466024439e83550dca088c3d14091811e024407dc2330e920d5413c86ec81230a642e3808f0466009417e82ff07d2126433f86a701220d54079810309361f1c3ce40f3803a1d9c39482230dad024614c802507d2126433e869d0cfe1a9c2e3808f004e156c2c182a5004a0d5414c81ad05f60bf417f8611078214ac2d185b3013a15143db83510c5209dc09f82ed02dd023e0138025003a0a6417e82ff0f0e1d743c185bf020610341f484990f0219fc33d867d0d06156c33586a70ce61a7415b8583054a023c30c852f06ba0e940998b6e811f16fc16985310a8a1af43db84df04ee1e1431b816e804f0094227843d035a14a400e829905fa0bfc1ab83530f0a20ec3c3875d092a142c0818781084e0242012c1ad004a07643be4025804a06b41ab8180804b06b43c882fd003a1d7c227843d0a520be407986fd057e00940138b1d15fe15ec58d4027804a0a640d6879105fe)) (q (ReplayFast.packedGroup 6 0xddc181868508d225020aec101126204044cc801306ee11a441f810112fe004c1ed8151083216d420b8199035e252c460886900da09c4072828082b7106420d84fd1059000e194800306c5056623384728283004c0a08157873624620a0c0130b4e16bc1ed858d0832105c20d839b071e24742bc81410ac222aa0a0c913078a243c19a814082930c2c44f414588c6119c4e5401383ba05142d385af07b6163400940398bfe23da009c039002605242164013882a105c009815707ba0f8c4194157882e1054009883107d220ba0a4c039082a105c0a4819d1051052620a841707da0f9c4504039807205140ee4039816e054420a84190286105c0ab803903ba24741e0853f01d223dc12f81bb122613ac0a48c63120d05262328bd908a900e601c8157028602dc08381510b4e105420c85b5082e0f0429f800101d215542f88c630c86097c0a48b71037613ac4cd403982ae02dc0a885a7082a10640a185b502b217c4321815b078203a42aa8c63007225120adc029128905660ab81070001055e05b815707120df41c389bf06de26920abc91d06f60e14489836f120d00e601c89a4829317cc34f851109ee119c4a041458aa22f1a0a0c14502820f3c277894103ca248a0a0c50d03ee05020a2c8ef11a223ac0f083c50af9050649983c5126d042e0858992827b148428a80fe825f04742a9410388ca0e142bc842f0d0902460488219003502460818c5b0121040e37382170035012e025882680d301a425e81ce802f172400b82770a6204ba011c5a70b4a05f4011815316a203340868867032502c62b883370205003600680b0827300346154137801a15a209ac00d0a7103f600680fc82670034190412d801a305a055c00d015502fe00680be815b00340564097801a025a094c00d17f502ce00680b2824f00345c34111801a177a065c00d0195043e0068b2c81af003406b410d801a2d7a00fc00d003d03fe006845281e303c450840fb801a0b744338677186103de102885c81e707a40f58a2281e307a40f58a2e80f3056c03c40ed82b612da075c169027903462e6847a818f135442c40c581a209b2061c0610b21028e00681fb00362f4204ec15f084501e62e0831e80e317044da40178b921502005c00b02f202dc12c400b8016075c0ea8070801705dc00b800b00e607e403c817703e62a0a048c01b042a085c36c4071803605d40bb8a7b03fa29ca00dc0710122006c1ac817502ee1ad2048c08109b6028a00dc04700e231740bb81750412051c2d686bf08a2006c00b844d0776024419783f107aa0edc1b84091877610fc005842716c60cfc00b800b00e501c6038872d04561b42047c1d501d9021e4c88a9a80f305dc280407182f205d40388bc10e4501c634980910de201c439382eb0e8e15743a18169186a1cfc2e2808700f205d426085810d6618b4146808f14ee0994546408f810e1d0c0b48c350e7e171403c80710e4e0bac3a3855d09821604359862d011e02460bc80b7058a0962047c0710e4e1bc40ea8c00810f0a94038872702f2096c12c82eb0e8e0ac4378819b01861eba03cc07905d61d1a03cc6930a0a05e43a1850b0e6a01de05e825e80e305e40bb82bb053604ec203829c80db12040da8bac80a30ea46114027853e0a6c25d85b0804b152c2a785ba803b00cc02c4019801a15ac2b7859e80270f941f783eb115900360068219045e08b402886d2801b01dc01382fb003a01c4012801300320034374807902de066c039870500da287418b8a1a80ef007403885d718b601dc0b74079804e00744b583bf0f4501de5ed827c804b007403b8025010e14743a487ab0eb201e43c3881d07721e62043c02500e2007403b80870e921eac3ac85d700f214d43c3881d0f31021e0f6802504f901e612e813f186a09f40b74025802601c400e8025004e14fc17f807915ea023c1088afb010e1792047c01d00e2153c28e8bdb0f55021e0ca80270d42181c4a98a8a80f301e418b801280f3004c038801d004a0654013853f05f60bfc5778aeb08b601e428e8af109d6143c34d85e1093a0bec01382ff15d60dfc2158a8880f3007403880790f55004e009808f01221eac047801300a208cc01382fb05f200745708091056a1e14043830b0f460ed43cb409180a2009c11583570dca25ac376408f804e0bec17c801d004a2b840388ae708ea0bfc57181950a7e15d428e8ae909d611640e1850e80f3175c5ed4013804a01dc0098445032606e4038c01d004a12a403882f9003a009401382ff00f22b8c17d8ae10aa22ba44bd807709521d5c16980130032112c22282fd06ee18bc1bd83b9077e02dc3cb86590f461c14063830b0206056c3c28767084208cc077867b0e82064c0e98139158207fc5644079803a154401382f905fe023c31780e5004e0be417d80f706fe01e2047c01d004a12a4038c3bd0f1d00960388077011e1ba436a802507ee052436e801d0bae0ee43708533018e2ffc4804071844e01dc38686cf003a0ee403886930e2e1c6c0b782e707ee1c4a047c077003a0ee41df808f0e3a1c3438b871b0d9e0b9c1aa8712811f01dc00984450322068401382f905f62b0c18c8ac080ef009403b808f0026003402c8091003a21540478bcf077a0efc06680251752135400e85d7004e0be417f80eb013a18bc2a884e6813b009c0784091803a) (ReplayFast.packedGroup 6 0xcec5818317063a2c1c4f5804d184600bc618812d0151012603080990236012408040a982c618aa018c02f027e00c4051408f805e30c40868142807b01ec107403583ae07bc541402793aa0c7454c4013811e00d401e8013037a06dc24080a9117a16c421c80bd011e00d4009803d037a06dc05488bd00c2072c2d889d50c720cec2728a8f00da0c640138a90815312040f581e9144227ac2d88439015202f631b8bd50bb212aa054c061039616c431c833b09ca2c0c0368319160e009e1d68c228027023c0098061039630c407c8027005e00f40058055021a058c0194013917a00d400981eb01520cec19e8b03161611a40728a51070e20fa054c035094d023e01a8087011e00d60f381d703de00d454140938126064a050c0e700bf037c01c4035807a21ac03081cb03de079c49f8035186200bc07c802702c6072c07c800b0152091400f403590d601840e585b1088207bc0f3893f001606dc02f803500e6043407c8ba902b204a201ac005006a1a440c9405f90d601840e585b1088204ec01381630aa6001411f8192807b089431b87ba802700f40d4819f036206cc53989d500262a6201eca8503d62b7a001c03d000612a42f4403385b2091402f801e8007057c62d80030142053c01e815f01221284631846d006602f416e86b509aa2da409c8147029a01941c783b3013e059c0b88449049a07420b8c0ff0976052a0b3c4fb048214f205ec15f09c61394198814f007a0244250846d0066015405e82db1782033435781090b5603fc25f816701ce04aa0b7c86b1109059e12581c9003d02f60af83570fa602f4631816704ee085411587c082cf059c3f687c50fb220741d987f082cf085c42d884b10a60b9c1d9885682c330dc50540c98192027a0afc03308da0cb41ac414f808206d400e40bd8676263a001cc63017a00f40da8c63116600cc19d83390662265c51f8a39146228ec52084790006053c521400382e20ddc001838f147904de09b83d6807b057c1ac84e50d8a0074020803d16d208920afc357077e12ba00cc2d9003200ea001c45f096a0bd41e284eb0d1610d432986610005057609f8bf4819f0b6c0668038815b0b740678163015a18ac07480570259056e05780bb0145056602480450071055e1c987c882a7054c0ab8a67070a29520abc37906f6296a0a9c4dd14d905460338038809714a402584f109e6138c0a5c4e50075012e3ba85288003000402540258002009207dc00101f505260008460828b00041b941438002069a04ac001012904ae000812a828300042e9412780021362056c0010159017e000805e8243000427c411580020d6a087c0010a31042e0008b8081b7000406d4109800213fa081c00118650406000812681530004363409980020452049c0010911022e000810e80db00045c140538002024a01dc0010b7500e60008152805b0a4c11f84308003000401688ef03d62342016c1e903e22502014c38b0655004e02081b517cd0006000833d100d00060ee801302a2050c000839b01d2004c000838f005224dc014802d0076014c01c402980260004182808b071e0e6c1cc810106ee01b44bf89af1216269c4a58029005a06642f1406d80260004182808b013202a4016806d007502a601485b502a209cc0098001071e0e641bb8983137e25344dd8467033215e40bd81f50c0a180c4c985f30d2a144c0ac81e109d225b44ad8c69052602241274099802600041cc8140811706d41de8bc480db014c00980010732169c2d783db0b1a01b44d9833503ee23ca036c08d00260ddc20a841b09d602a435486990cbe0d8c17b83e10291014e00980010732169c2d783db0b1a0e6c0808419082e106c1e2889d11560c2c4d7890b09d617bc39786a88073004c00083990b4e16bc1ed858d005a004c000839b02020f6c0a1814b126224cc19a81250072056a01dc02d002600041cd839906ee272c48c84eb1282119c054862102121a64477865f066a17bc4d8402d807615e40168940807700b4009800107322512016c01300020e6401d8145005900ee19d8000805b004c000839b07320c141bb83bd005a262c48e808d16da06540cc8bc512a100b60098001060a0ddc2bc802d011a07a45b688df032a06645e288d4805b004c0ab8001802602f40ae801307b600041ce802d00a600ec01582f300260ddc036897701321a144e5406d80560bcc00983770832105c090806d01120dd4274810312e901b60098377065500ee0a885b505e609c4036801306ee240c48e88ff11f21194132803b08aa23da01dc4ed0832105c32086430c12185434a803b047a14440ca80890a7e10ec1ba4053805a004c1ed8001073a057402983191169014e179805301160c6445c405380260ddc1958319119500b600983db00020e741798377120e26944b4808b09da014c05385f30d3e1aa44d04001800200b4029c907005224b2016c02b005a23da000c001125a000448380130722266c046897d06ee2ec463488690be2252430181990ab22682000c01306ee0004029846908aa20fc32385f5032a1544235801307220ddc5e2810b18d2094c305405380260e441bb893711ee023405385f10c86057a000c01307220ddc5d8886902be191c2fa860700a611a40bd80010217240c0cc88f88003004c1bb8c69000202340854053926e014c47b415f8026))) (q (q (ReplayFast.packedGroup 6 0x10c3f3821710a1010e11782190f8500de495822f04321f52010c011004100c600582a50062009c10b886310ca205c03c88508063002c152822f04321ec43ea87c300f21f3a000c0010626020c06b4021837a1eea00ec1e91085006e2c380b0802731b409f89730882043a008c0110036007400984d5009a0164017885c803b004c022816d0085006e00d8013003a1ad200dc013008a0074105801b00f500760098050803707ec00d8c49027e0824106848509ae04f44ae4013806e00c4349807b009a00440108059003a00bc009404d801e021a01bc031001600dc22e825110c100de01880370d2601ec3fe816900220b74005803316b61afc41c835900020edc1874037806200440058061091e0aec438815d103200dc473404185262dca01bc441123500c60228031006e010426a8011041e01fc010801d0027236c0f881eb0025010601b82030082004401b8031008a2f6c2e882dd0016007402680a0806f01145ed85d10b46002c01b80cd06ca0b341498bec806f011401884d506aa00da026c29517420b3408c833e806f0044026803316b6083c03f8243061e10dc0ae83b3006d00ce4518033139900c60228bdb0ba2135400882dd0016018405380bf00a6062c01840bf8c7e00bc08540538016011403084d5091e014c0ae820e80630cec005835500620c4418785cf0882245413a405380220cec5ad8030806700cc18d893d03d6281a022c0110d4500ce0f481f1114623144e6401381ee2812008c0110026014c2018b788027004402986b516f201f45ba84d5032a07ec00d800b00662f6c2e882cd020e02fc01e805710ba004c2e781330676022422b806f119a076c48b40338022014c35a8b79008a053409f814703f6006c5ed85a1054606f442e802f006502de2b580fe80a7004443c801118b6014a043c005010d0276472809d07be2242056c0d109c219ec13b862d0fae2fa43ee409b900a1fbc3ff80d912d5017e40688090ff21fa45f4863501a1014e0de801109aa002c02a805703720624101805f00a6026c0fd801b02d602b4166812d11d102b60fd801b038e071414a80c101fd026e00581bd00aa015c0dc8203002213545ed85db182207ec00d809b059a02b41e0409b8016039c04d405383f6006c16e80db01c2014c05b829500ce03f4082405f83f6006c3e6811d01f500b6016805e8183043406040f7940e0c5c50640f5912e21cc444887f07660b9c44640f391d2140a06cc0d90fdd03a606983670781036640182770fb502f6090839c8163162401d40af83f6006c433812f012d029e14a81170599023609187cc804b0234115822d1025008e52f8a5706322742008c1fb0036002c00881b9037a05b40c48187014a008c3498024813707ec00d82dd038a0a540868038804b05b41ac885d03f6006c16e800b058e0aec5d0859701b205a402b862b00ce007c0e880af013610e422483b30d61008e01789110d8a05a40114013931a26b2008c1bd0022004c42e81b9030e03dc10181fb00360b74005805701ca037c073803900ce164400f802510e9017e0e88449049d004e00881bd05ba002c0178911002604741df80a500bd004e0fd801b00261f32008c1bd03f6006c16e800b0d820044451885d0372263c0c382030a86015c07882ef01be039c01c8295025a0b345d0884e802301ec0de81fb0036002c01787cd10ce04cc08e8011008e03ec052c08106b1023e3158c22811b1fec117889a80e303cc494405196ea173c098404d9146273418e80f3124a2432018c47103d600c2024c99713f607c4520404396ea0d6201fc073001e0d54188403d827e05340ad80e8806b16a42dc84e68063081c46e89ef062e27c2015c0dd01c600e2013c7b50fce202c40980710fa1004e01f807b0a3e0442005c00b002601340b7803500c200ac02181ef004e01244ea4027802601340b7803500c200ac02181ef06762a3c01386bf06322a441d1847f061a0d6412183b50079009e35f8a99004e0c5c0188a910d1e083a021c013005605bc01a8061009a002c02189dd009300c404788e68087004c026816f006a018419d802b00862aa435f8319155e0e8c23f8ba506b2090c1d78005133e10a408180728087243446680310086068a018c147006230c2015c16f006a0cec030804d00260b740058203040a0124052808d15362a3c01580bd13aa0c645488051069a173c54a8a9306820e0434286410ca211bc3df408d80260b740b7803504060124052820506760184026800b03de2aa401580bd13ba0c645578051069a308c55c8ab5070202341cf80a70bda0cf432f8abb078a0d7a043c011026500d60268035010d02960268a4103de28d2024c061009230a204cc061097a2e84058832e80b7000c0a786be809b01340f581e703aa2b2c0f48a2100260264563819701f22b1c35f805b13d60c64583847f06220e8c1d78243000a267c1ac85530852040a02dc1fb11662c1c0b9860d0c8a0cf4072805b16160e1c528409980c20b740058203040a02f44f58c4b01f212040308319160e01441d78b090132029452840bd805e010405e404d8026013435f81e703d62c340ea8acb03d22884030833b16060c5c18e8b0713d61a3c3378c31041e03d4018c33d006103e619d8b02817b30c40b180fa809b07ac0f381d51596004c1018b0d03d2288403082dd0016) (ReplayFast.packedGroup 6 0x1403d885d000600240b683bb0e5620f41db8091036e083c41c805b01be039402b807d00e2012409c81d1070e0e2c149803901e2027c1f88156801300140018001001200340b4800f10ba00140db80010006002c41e83590576080c16e8ba103a2165c033808e801f002c00682bb00f600140018001107a029440c820c801b00140018001001a00260da8008801b001c0db89cd0002120400186c100f6001416e800b095611ac23680f10022308c1d683b3069a1cac19f850b00360092004c6bf06b1001e03d8005000600040058007036a1f3410582bf107a2062003c867091e06dc01e8481030a061c10680af001200b40434005800618e40b680030c721a4c0008005000618e416b800b00f6001c42e806902d220f4053835912e60a541a8862b0f79001e001807b0002001431c82d7001600bc4888169058a30c4031805d0c561ef40074005800a000c31c82d70002002c0b481b710ba001c06e812b01d60a5402c400797661a4402c400580d6000c31c86c50baa00dc31c800b054a0b1415d8031008613040138217012e03bc40b400386ae000c000800500b6065425484a1094a06d4356800700e22da403e813f001620e435f807b009a024400980b30782015c07280a30092049404480d3081214a4006401380060004002805b032a12a425084a5036a1ab400380710d7e2da40a686b5001620e4048805701ca028c0248089002a2e84009833e802b071c14980ff01d2027a009c00b059a162c006c02901e1001e00586b516d201f42c886bf00ea01ec00082dd0f9a0234247802f0146001c5f284e50076002c35f8839018a000402d800b00f6023404482dd0f9a041c035804f001a0f041d580c90596094c009809b045603d444188870b7e0272009ca3702a601bc1808aaa800f02640748bb4800b0d5c62d80050006004c0ae80c7000d004e00182dd0122038c42e81b7030e080c015806700a5001e0028001000612a403d8bb305ba1284048800b0026139400383b3072a0e645f1801d007602c429e4007800212a425084a5000600140ae8bb316f201ec10789cd00261394024898f037e05f416e8091091a002c15283c10a062d8c19c80a902aa0cc40048039003a04dc01d81450a5604d40e3814104be1414003822b010a19c41be8a0903d6289a009c001000612a403d815d041e273416e84a10122002c04183af18462ea403084e5003900160008003001612a403d8867091e129425081b702ba05f40c28b790676002c03d8867091e0244045800b018601ec433848f17660b74048800109ca0cf4199803f007604dc002800d876614f408a80bc800b0b7403d800b01860004272803b0a560cf44338073001206fc247806b0122123415283c10a06051409a8155038e02ec282800d00be001c48f8004801b0004246800b054a08ac00680131042220c4478a3707ca07ac01180b91649004e2e38823110e09bc03c400d801a225443b888f0a8a06945f4400d98a219fc35385451046221c1378268800f036402f8005015a1a945dd40058fbe005c3fa4003801a000400284a50952015402b80030002217407380e501be024400580150256004c14a829300ca007c04f82c104be0e440254005800e011c0024015802a07a40f8893e800b003400084a9000e273403d84a5094206dc02280050971001e1ab800d000212a462d800b10ba00cc4e6807b094a12840db80050782308c041839507322df4166829300ed001642e8c6d001600cc1d9806116c6001400381930082072a030c00100220eb40a5404582c62ecc079400d808a015419d800b00c2047c035801500190186005802f122200040358c3100ba0394050801500070d54001403f86aa00fc0028ba4808b316c1ab8045000212a403d800b1186018408e80b680c3139419d84a5094212a4048833d0666007401d84bf01fe04d408a8121043a0f0200ec4a5094216ac055801d059901161ab800b18ce0afc00084a90fa601142e384e500f6319400580c3007614ac63382950b621124030848f067612342a9833d06aa0014004824717d601b40db81550126109429d867f07820dd4353834f073902ee19e8b7d059902de08f811702ba01b6067806c811704745d480cb0a05006624f801901160b32058c10904bd029e000883d12c9025e431886501da205a043c4ab08d6097a041c011139901e61f5861c80db06dc02cc481021d014e05d809680a3030c03085e7012900d616e8b7509b600860618094803b0b6401d806d016d00460388319003a01c418c85b703d62892000c0010022222a009c0df01420a540954001800200440058021002600d402a800d805e037c07383550019004e01080010022002c01a885d00a2139c2d180df01ce06e40958293052a2fb400980a080a3133c4d18973052a028201cc16103d607a4515402180220084349863880430044010863902d20b5c0008011001621740dc80df025603ac14a8013007100ce25d805080430044000863900160b146188011000218e40b4800b005e244402e80cf00c605b403d84770372122c007c35106b1003648881488003008401a80910022002c02985d7001a139c26981bd044a00cc42e8131118e00140078911007e05940004033802221040c68033001e231a029c011004201ec3fe81bd0449014614b81cc808b035411588368087)) (q (ReplayFast.packedGroup 3 0x80c0b18150800b135416e8867091e0024002805116f1001e005800100060894003885d001e080c16e857f178a11b400980a10021004e03388f480230004001822501060d541d1400f800608945b4800b0002001c0ad800b0002000c2bf844710ba0a4c5b4807d0b22097c40f847d09ca049a003c4d510ce123c0028b7916d212042bf881f0629001603f823b02b9000e0008003000a001c00783b9077e0d6404086bf016a06d42cb83310105003e0038001000a000c00580350bd1003616e820f0416025403e859080130b74010820a800f000c00483b7000e00040068481036a308c255846d01050036003800b0002) (ReplayFast.packedGroup 1 0x10006001408986a2800b316c00180910002002c11282dd09aa001c24f85d70946001442e854d012a003400c859110da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18167 : (runProg 6 (evenMask 217) (s18167,get4 s18167 0) p18167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h72 h76 h82 h88 h90 h92 h100 h102 h104 h108 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18167 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4886 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,(R (R Z6905 u82 82) u92 92),Z1155,Z1155⟩,(R u102 Z2388 102),Z3489⟩,⟨⟨(R u79 Z346 79),Z5733,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z7199 u82 82),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,(R u113 Z2624 113),Z3761⟩,⟨⟨(R u79 Z659 79),(R Z6122 u92 92),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1726 36),Z7693,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u113 Z2958 113),Z4172⟩,⟨⟨Z940,(R Z6470 u92 92),Z940,Z940⟩,Z2145,Z3199,Z4632⟩⟩,⟨⟨⟨Z35,Z5144,Z35,Z35⟩,⟨(R u24 Z1191 24),(R Z6990 u118 118),(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R (R Z2476 u40 40) u44 44),Z3579⟩,⟨⟨Z459,Z5843,Z459,Z459⟩,⟨Z1497,(R Z7249 u82 82),Z1497,Z1497⟩,Z2680,Z3849⟩,⟨⟨Z715,(R Z6174 u82 82),Z715,Z715⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z7757 u118 118),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,(R u90 Z3006 90),Z4252⟩,⟨⟨(R u24 Z976 24),(R Z6564 u118 118),(R u24 Z976 24),(R u24 Z976 24)⟩,(R Z2210 u44 44),(R u127 Z3248 127),Z4708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5261,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1264 90),(R (R Z7051 u82 82) u118 118),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2530 113),Z3632⟩,⟨⟨Z503,Z5996,Z503,Z503⟩,⟨(R u90 Z1533 90),(R Z7333 u92 92),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u22 Z2768 22),Z3882⟩,⟨⟨(R u79 Z745 79),(R (R Z6228 u82 82) u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R Z7817 u118 118),Z1977,Z1977⟩,Z3075,Z4360⟩,⟨⟨(R u22 Z1025 22),(R Z6694 u118 118),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u108 (R Z2289 u100 100) 108),(R u63 Z3267 63),(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5463,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z7143 u118 118),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,(R u49 Z2547 49),Z3703⟩,⟨⟨(R u76 Z602 76),Z6062,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u24 Z1617 24),(R Z7643 u92 92),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u24 Z2872 24),(R Z4028 u72 72)⟩,⟨⟨(R u15 Z768 15),(R Z6342 u118 118),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2107,(R u127 Z3151 127),Z4492⟩,⟨⟨(R u22 Z1083 22),(R Z6791 u118 118),(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2352,Z3320,(R Z4835 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4896 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1176 u88 88),(R Z6911 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u102 Z2394 102),Z3498⟩,⟨⟨Z406,Z5737,Z406,Z406⟩,⟨Z1468,(R (R Z7229 u82 82) u92 92),Z1468,Z1468⟩,(R u113 Z2635 113),Z3765⟩,⟨⟨Z689,Z6134,Z689,Z689⟩,⟨Z1765,(R Z7721 u118 118),Z1765,Z1765⟩,Z2976,Z4188⟩,⟨⟨Z950,(R Z6490 u92 92),Z950,Z950⟩,Z2155,Z3219,Z4652⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5174,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z7031,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,(R u108 (R u104 Z2498 104) 108),Z3586⟩,⟨⟨(R Z484 u26 26),Z5850,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,(R (R Z7255 u82 82) u118 118),Z1503,Z1503⟩,Z2691,Z3861⟩,⟨⟨Z722,(R Z6190 u82 82),Z722,Z722⟩,⟨(R Z1896 u38 38),(R Z7766 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3012,Z4324⟩,⟨⟨(R u24 Z981 24),Z6586,(R u24 Z981 24),(R u24 Z981 24)⟩,(R u108 Z2217 108),(R u127 Z3252 127),Z4724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5311,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1271 90),(R Z7108 u92 92),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2534 113),Z3652⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6026,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1542,(R Z7424 u92 92),Z1542,Z1542⟩,(R u63 Z2820 63),Z3886⟩,⟨⟨(R u79 Z749 79),Z6256,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),Z7850,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z3096 u44 44),Z4368⟩,⟨⟨Z1069,Z6706,Z1069,Z1069⟩,Z2316,(R u63 Z3271 63),(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5596,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,Z7167,Z1366,Z1366⟩,(R u49 Z2551 49),Z3718⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z6078,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z7651 u92 92),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,Z2912,(R Z4040 u72 72)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6412,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2121,(R u127 Z3162 127),Z4512⟩,⟨⟨(R u24 (R u22 Z1088 22) 24),Z6835,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,Z2360,Z3357,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4901 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,(R Z6916 u82 82),Z1181,Z1181⟩,(R u63 (R u15 Z2420 15) 63),Z3540⟩,⟨⟨(R u1 Z426 1),Z5745,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1473,(R Z7239 u82 82),Z1473,Z1473⟩,(R u36 Z2657 36),Z3794⟩,⟨⟨Z696,Z6146,Z696,Z696⟩,⟨(R Z1814 u100 100),Z7737,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2989 u26 26),Z4212⟩,⟨⟨Z967,Z6510,Z967,Z967⟩,(R u108 Z2165 108),Z3226,Z4672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5186,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1199 24),(R Z7037 u82 82),(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u49 Z2515 49),Z3593⟩,⟨⟨(R u90 Z491 90),Z5870,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1510,(R Z7264 u82 82),Z1510,Z1510⟩,(R Z2699 u100 100),Z3868⟩,⟨⟨(R u15 Z728 15),(R Z6200 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7784,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u63 Z3025 63),Z4328⟩,⟨⟨(R u24 Z987 24),(R Z6624 u118 118),(R u24 Z987 24),(R u24 Z987 24)⟩,Z2241,(R u127 Z3256 127),(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5451,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u90 Z1320 90),(R Z7126 u118 118),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2538 113),Z3661⟩,⟨⟨(R u79 Z550 79),(R Z6036 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7451 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2837 127),(R Z3990 u72 72)⟩,⟨⟨(R u79 Z753 79),Z6292,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2029,(R u108 Z3111 108),Z4448⟩,⟨⟨(R Z1074 u86 86),Z6744,(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2342,(R u127 Z3292 127),(R Z4810 u72 72)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5606,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1390 u92 92),(R (R Z7176 u82 82) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2593 u82 82) u118 118),Z3724⟩,⟨⟨(R u15 Z622 15),Z6098,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R Z7659 u92 92),Z1659,Z1659⟩,(R u113 Z2940 113),Z4130⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6438,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2133,(R u127 Z3166 127),Z4536⟩,⟨⟨(R u24 (R u22 Z1092 22) 24),(R Z6854 u118 118),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,(R u102 Z2376 102),Z3417,(R Z4853 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5115,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R Z6944 u118 118),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3560⟩,⟨⟨(R u65 Z441 65),Z5750,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R Z7245 u82 82),Z1490,Z1490⟩,(R u36 Z2666 36),Z3842⟩,⟨⟨Z707,(R Z6164 u118 118),Z707,Z707⟩,⟨(R u36 Z1822 36),Z7744,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3002,Z4236⟩,⟨⟨Z972,Z6536,Z972,Z972⟩,(R u108 Z2176 108),(R u63 Z3234 63),Z4692⟩⟩,⟨⟨⟨Z88,Z5219,Z88,Z88⟩,⟨Z1235,(R Z7044 u82 82),Z1235,Z1235⟩,(R u113 Z2526 113),Z3616⟩,⟨⟨(R u76 Z498 76),Z5980,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u22 Z1520 22),(R (R Z7281 u82 82) u118 118),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u113 Z2739 113),Z3876⟩,⟨⟨(R u15 Z741 15),(R Z6218 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z7794 u118 118),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u127 Z3056 127),Z4348⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z6666 u118 118),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,(R u108 (R u76 Z2278 76) 108),(R u127 Z3261 127),(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z5459,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z7135 u118 118),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R u49 Z2543 49),Z3683⟩,⟨⟨(R u79 Z557 79),Z6044,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7485,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2850 127),(R Z4006 u72 72)⟩,⟨⟨(R u15 Z761 15),Z6326,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u63 Z3126 63),Z4468⟩,⟨⟨(R u24 (R u22 Z1079 22) 24),(R Z6755 u82 82),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,Z2347,(R u127 Z3297 127),(R Z4827 u72 72)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5700,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,(R (R Z7190 u82 82) u92 92),Z1403,Z1403⟩,(R u49 Z2610 49),Z3756⟩,⟨⟨(R u79 Z647 79),Z6108,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7684 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2952 113),Z4148⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6454 u92 92),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2141,Z3194,Z4548⟩,⟨⟨(R u22 Z1096 22),(R Z6881 u118 118),(R u22 Z1096 22),(R u22 Z1096 22)⟩,Z2381,Z3456,(R Z4857 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4887 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1167,(R Z6906 u82 82),Z1167,Z1167⟩,(R u102 Z2389 102),Z3493⟩,⟨⟨(R Z349 u72 72),Z5734,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R Z7200 u82 82) u118 118),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,(R u113 Z2632 113),Z3762⟩,⟨⟨(R u79 Z660 79),(R Z6124 u92 92),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),(R Z7695 u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2961,Z4176⟩,⟨⟨Z941,(R Z6472 u92 92),Z941,Z941⟩,Z2146,Z3200,Z4636⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5146,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1192 24),(R Z6999 u118 118),(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R Z2477 u44 44),Z3581⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5846,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1499,(R Z7251 u82 82),Z1499,Z1499⟩,Z2684,Z3854⟩,⟨⟨Z717,(R Z6176 u82 82),Z717,Z717⟩,⟨Z1871,Z7763,Z1871,Z1871⟩,(R u90 Z3009 90),Z4318⟩,⟨⟨(R u24 Z977 24),Z6566,(R u24 Z977 24),(R u24 Z977 24)⟩,(R Z2211 u44 44),(R u127 Z3249 127),Z4712⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5265,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1265 90),(R Z7052 u82 82),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2531 113),Z3637⟩,⟨⟨(R u90 Z504 90),Z6006,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1536,(R Z7334 u92 92),Z1536,Z1536⟩,Z2806,Z3883⟩,⟨⟨(R u79 Z746 79),(R Z6230 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,Z7837,Z1989,Z1989⟩,Z3086,Z4362⟩,⟨⟨Z1037,(R Z6696 u118 118),Z1037,Z1037⟩,Z2295,(R u63 Z3268 63),(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5503,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z7144,Z1341,Z1341⟩,(R u49 Z2548 49),Z3704⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z6066,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u24 Z1623 24),(R Z7646 u92 92),(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R u104 Z2891 104),(R Z4032 u72 72)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6344 u118 118),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2108,(R u127 Z3152 127),Z4496⟩,⟨⟨(R u22 Z1085 22),(R Z6819 u92 92),(R u22 Z1085 22),(R u22 Z1085 22)⟩,Z2354,Z3324,(R Z4838 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4898 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1177 u88 88),(R Z6913 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2397,Z3500⟩,⟨⟨(R u1 Z414 1),Z5740,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1469,(R (R Z7235 u82 82) u92 92),Z1469,Z1469⟩,(R u113 Z2636 113),Z3769⟩,⟨⟨Z690,Z6136,Z690,Z690⟩,⟨(R u36 Z1770 36),(R Z7728 u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2977,Z4196⟩,⟨⟨Z960,(R Z6492 u92 92),Z960,Z960⟩,Z2156,Z3222,Z4656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5177,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z7032 u118 118),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,(R u49 Z2509 49),Z3587⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5856,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1504,(R Z7256 u82 82),Z1504,Z1504⟩,(R Z2694 u100 100),Z3863⟩,⟨⟨Z723,(R Z6194 u82 82),Z723,Z723⟩,⟨Z1897,Z7767,Z1897,Z1897⟩,Z3018,Z4325⟩,⟨⟨(R u24 Z982 24),(R Z6594 u118 118),(R u24 Z982 24),(R u24 Z982 24)⟩,(R u108 Z2218 108),(R u127 Z3253 127),Z4728⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5432,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,(R Z7112 u92 92),Z1273,Z1273⟩,(R u113 Z2535 113),Z3654⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6028,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1545 90),(R Z7442 u118 118),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u63 Z2823 63),Z3946⟩,⟨⟨(R u79 Z750 79),Z6260,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R Z7851 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u108 Z3100 108),Z4424⟩,⟨⟨(R Z1070 u86 86),(R Z6712 u118 118),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2318,(R u63 Z3272 63),(R Z4807 u72 72)⟩⟩,⟨⟨⟨Z247,Z5597,Z247,Z247⟩,⟨Z1381,(R Z7168 u118 118),Z1381,Z1381⟩,(R u113 Z2569 113),Z3719⟩,⟨⟨Z618,Z6080,Z618,Z618⟩,⟨(R Z1655 u92 92),(R Z7654 u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u49 Z2920 49),(R Z4044 u72 72)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z6426,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2125,(R u127 Z3163 127),Z4524⟩,⟨⟨(R u24 (R u22 Z1089 22) 24),(R Z6837 u118 118),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,Z2361,Z3395,(R Z4848 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4902 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R Z6930 u118 118),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3542⟩,⟨⟨(R u65 Z434 65),Z5747,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,(R Z7240 u82 82),Z1478,Z1478⟩,(R u36 Z2661 36),Z3797⟩,⟨⟨Z697,Z6148,Z697,Z697⟩,⟨(R Z1815 u100 100),Z7738,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2990 u26 26),Z4224⟩,⟨⟨Z969,Z6512,Z969,Z969⟩,Z2168,(R Z3227 u118 118),Z4676⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5189,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1200 24),(R Z7038 u82 82),(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u49 Z2518 49),Z3595⟩,⟨⟨Z492,Z5958,Z492,Z492⟩,⟨(R u22 Z1514 22),(R Z7266 u82 82),(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2700,Z3873⟩,⟨⟨(R u15 Z731 15),(R Z6204 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7791,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u63 Z3037 63),Z4340⟩,⟨⟨(R u24 Z988 24),Z6628,(R u24 Z988 24),(R u24 Z988 24)⟩,(R u108 (R u76 Z2272 76) 108),(R u127 Z3257 127),(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5456,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u90 Z1321 90),Z7128,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2540 113),Z3665⟩,⟨⟨(R u79 Z551 79),Z6038,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7457,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2840 127),(R Z3992 u72 72)⟩,⟨⟨(R u79 Z757 79),Z6298,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u104 (R u102 Z2058 102) 104),(R u108 Z3114 108),Z4452⟩,⟨⟨Z1075,(R Z6749 u82 82),Z1075,Z1075⟩,Z2343,(R u127 Z3293 127),(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z5607,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1392 u92 92),(R Z7177 u82 82),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2594,Z3733⟩,⟨⟨(R u15 Z634 15),Z6100,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7674 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2943 113),Z4132⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6442 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2134,Z3175,Z4540⟩,⟨⟨(R u22 Z1093 22),Z6870,(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2377,Z3418,(R Z4854 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5125,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1187 24),(R Z6973 u92 92),(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u127 (R u79 Z2447 79) 127),Z3572⟩,⟨⟨(R u65 Z449 65),Z5751,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1494,(R (R Z7246 u82 82) u118 118),Z1494,Z1494⟩,(R u36 Z2667 36),Z3843⟩,⟨⟨Z708,Z6166,Z708,Z708⟩,⟨(R u36 Z1828 36),(R Z7746 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3003,Z4240⟩,⟨⟨Z973,Z6548,Z973,Z973⟩,(R u108 Z2177 108),(R u63 Z3238 63),Z4696⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5236,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1256 u26 26),(R Z7045 u82 82),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2527 113),Z3618⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z5982 u92 92),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 Z1527 90),(R (R Z7288 u82 82) u118 118),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u113 Z2744 113),Z3878⟩,⟨⟨(R u79 Z742 79),(R Z6220 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7796 u118 118),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u127 Z3063 127),Z4352⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R Z6668 u118 118),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R u108 (R u76 Z2281 76) 108),(R u127 Z3263 127),(R Z4781 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5460,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z7136,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,(R u49 Z2544 49),Z3684⟩,⟨⟨(R u76 Z593 76),Z6050,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7486 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2852 127),(R Z4008 u72 72)⟩,⟨⟨(R u15 Z762 15),Z6328,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2083,(R u63 Z3127 63),Z4472⟩,⟨⟨(R u24 (R u22 Z1080 22) 24),(R Z6761 u82 82),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,Z2348,(R u127 Z3298 127),(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5705,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1412,(R Z7191 u82 82),Z1412,Z1412⟩,(R u113 Z2621 113),Z3758⟩,⟨⟨(R u79 Z648 79),Z6110,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7686 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2953 113),Z4160⟩,⟨⟨(R Z888 u26 26),(R Z6455 u92 92),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2142,Z3195,Z4552⟩,⟨⟨Z1129,(R Z6884 u82 82),Z1129,Z1129⟩,(R u102 Z2382 102),Z3458,(R Z4858 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4888 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R Z6907 u82 82),Z1168,Z1168⟩,(R u102 Z2391 102),Z3495⟩,⟨⟨(R u24 Z365 24),Z5735,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1447,(R (R Z7227 u82 82) u92 92),Z1447,Z1447⟩,(R u113 Z2633 113),Z3763⟩,⟨⟨Z669,Z6130,Z669,Z669⟩,⟨(R u102 Z1755 102),Z7701,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2965,Z4180⟩,⟨⟨Z948,(R Z6482 u92 92),Z948,Z948⟩,Z2153,Z3201,Z4640⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5171,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z7007 u118 118),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,(R (R Z2479 u40 40) u44 44),Z3582⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5847,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1500,(R Z7253 u82 82),Z1500,Z1500⟩,Z2686,Z3858⟩,⟨⟨Z719,(R Z6182 u82 82),Z719,Z719⟩,⟨Z1885,(R Z7764 u118 118),Z1885,Z1885⟩,(R u90 Z3010 90),Z4320⟩,⟨⟨Z978,Z6568,Z978,Z978⟩,(R Z2212 u44 44),(R u127 Z3250 127),Z4716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5266,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1267 90),Z7073,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2532 113),Z3639⟩,⟨⟨Z512,Z6014,Z512,Z512⟩,⟨(R u90 Z1538 90),(R Z7340 u92 92),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u63 Z2814 63),Z3884⟩,⟨⟨(R u79 Z747 79),(R Z6232 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1993,(R Z7838 u118 118),Z1993,Z1993⟩,(R Z3092 u44 44),Z4364⟩,⟨⟨Z1063,Z6697,Z1063,Z1063⟩,Z2300,(R u63 Z3269 63),(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5507,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,Z7159,Z1343,Z1343⟩,(R u49 Z2549 49),Z3710⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z6070,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u24 Z1624 24),(R Z7648 u92 92),(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R u104 Z2902 104),(R Z4036 u72 72)⟩,⟨⟨(R u79 Z787 79),(R Z6402 u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2115,(R u127 Z3153 127),Z4500⟩,⟨⟨(R u22 Z1086 22),(R Z6823 u92 92),(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2355,Z3326,(R Z4842 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4899 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1179 u88 88),(R Z6914 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3505⟩,⟨⟨(R u1 Z415 1),Z5742,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,(R (R (R Z7236 u82 82) u92 92) u118 118),Z1470,Z1470⟩,Z2647,Z3771⟩,⟨⟨Z694,Z6138,Z694,Z694⟩,⟨(R Z1812 u100 100),(R Z7730 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2986,Z4204⟩,⟨⟨Z965,Z6494,Z965,Z965⟩,(R Z2162 u44 44),(R Z3224 u118 118),Z4660⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5182,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z7034 u118 118),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,(R u49 Z2511 49),Z3589⟩,⟨⟨(R u76 Z486 76),Z5865,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u22 Z1508 22),(R Z7262 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R Z2697 u100 100),Z3864⟩,⟨⟨(R u15 Z726 15),(R Z6196 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1905 102),(R Z7768 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3019 63),Z4326⟩,⟨⟨(R u24 Z983 24),Z6598,(R u24 Z983 24),(R u24 Z983 24)⟩,(R u108 Z2223 108),(R u127 Z3254 127),Z4732⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5436,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1280,(R Z7115 u92 92),Z1280,Z1280⟩,(R u113 Z2536 113),Z3656⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6030,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1550 u86 86),Z7444,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u63 Z2826 63),(R Z3980 u72 72)⟩,⟨⟨(R u79 Z751 79),Z6272,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u104 Z2004 104),(R u108 Z3105 108),Z4440⟩,⟨⟨(R Z1071 u86 86),(R Z6714 u82 82),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2319,(R u63 Z3274 63),(R Z4808 u72 72)⟩⟩,⟨⟨⟨(R u22 Z261 22),Z5601,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1388 u92 92),Z7169,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2570 113),Z3721⟩,⟨⟨(R u15 Z620 15),Z6086,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1656 u88 88),(R Z7656 u92 92),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u49 Z2921 49),(R Z4048 u72 72)⟩,⟨⟨(R u79 Z794 79),Z6428,(R u79 Z794 79),(R u79 Z794 79)⟩,Z2130,(R u127 Z3164 127),Z4528⟩,⟨⟨(R u24 (R u22 Z1090 22) 24),Z6844,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,Z2364,Z3412,(R Z4851 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5091,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R Z6934 u92 92),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,(R u127 (R u79 Z2437 79) 127),Z3553⟩,⟨⟨(R u65 Z437 65),Z5748,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,(R Z7242 u82 82),Z1481,Z1481⟩,(R u36 Z2664 36),Z3823⟩,⟨⟨Z702,Z6154,Z702,Z702⟩,⟨Z1817,(R Z7739 u118 118),Z1817,Z1817⟩,(R u90 Z2995 90),Z4228⟩,⟨⟨Z970,Z6522,Z970,Z970⟩,(R u108 Z2173 108),(R Z3228 u118 118),Z4680⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5209,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1201 24),(R Z7042 u82 82),(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u49 Z2524 49),Z3596⟩,⟨⟨(R u76 Z496 76),Z5960,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u22 Z1515 22),(R (R Z7270 u82 82) u118 118),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u49 Z2706 49),Z3874⟩,⟨⟨(R u15 Z732 15),(R Z6210 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1957 102),(R Z7792 u118 118),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3050 127),Z4342⟩,⟨⟨Z1006,Z6658,Z1006,Z1006⟩,(R u108 Z2274 108),(R u127 Z3258 127),(R Z4765 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5457,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u90 Z1324 90),Z7131,(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2541,Z3668⟩,⟨⟨(R u79 Z555 79),Z6040,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7459 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2841 127),(R Z4000 u72 72)⟩,⟨⟨Z758,(R Z6302 u92 92),Z758,Z758⟩,(R u104 (R u102 Z2059 102) 104),(R Z3119 u92 92),Z4456⟩,⟨⟨(R u24 (R u22 Z1077 22) 24),(R Z6753 u82 82),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,Z2344,(R u127 Z3294 127),(R Z4812 u72 72)⟩⟩,⟨⟨⟨Z300,Z5635,Z300,Z300⟩,⟨Z1393,(R Z7185 u82 82),Z1393,Z1393⟩,(R u49 Z2597 49),Z3735⟩,⟨⟨(R u79 Z645 79),(R Z6102 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7675 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2946 113),Z4140⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6444 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2135,Z3177,Z4542⟩,⟨⟨(R u22 Z1094 22),Z6878,(R u22 Z1094 22),(R u22 Z1094 22)⟩,Z2378,Z3420,(R Z4855 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5141,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1189 24),(R Z6979 u92 92),(R u24 Z1189 24),(R u24 Z1189 24)⟩,Z2454,Z3575⟩,⟨⟨(R u65 Z452 65),Z5831,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R Z7247 u82 82),Z1495,Z1495⟩,Z2669,Z3847⟩,⟨⟨Z711,Z6168,Z711,Z711⟩,⟨(R u36 Z1834 36),Z7747,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u90 Z3004 90),Z4244⟩,⟨⟨Z974,Z6553,Z974,Z974⟩,Z2187,(R u63 Z3241 63),Z4700⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5244,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1259 u26 26),(R Z7047 u82 82),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2528 113),Z3619⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z5986,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1530,(R (R Z7290 u82 82) u118 118),Z1530,Z1530⟩,(R u113 Z2745 113),Z3880⟩,⟨⟨(R u79 Z743 79),(R Z6222 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7814,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3068,Z4356⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z6670,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,(R u108 (R u76 Z2284 76) 108),Z3264,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5461,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z7139,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,(R u49 Z2545 49),Z3686⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z6054 u92 92),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7629,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2855,(R Z4020 u72 72)⟩,⟨⟨(R u15 Z766 15),Z6334,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2084,(R u63 Z3128 63),Z4484⟩,⟨⟨(R u22 Z1081 22),(R (R Z6762 u82 82) u118 118),(R u22 Z1081 22),(R u22 Z1081 22)⟩,Z2349,(R u127 Z3299 127),(R Z4833 u72 72)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z5729,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z7192 u82 82),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,(R u113 Z2622 113),Z3759⟩,⟨⟨(R u79 Z657 79),Z6118,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7688,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2955 113),Z4164⟩,⟨⟨Z917,(R Z6456 u92 92),Z917,Z917⟩,Z2143,Z3197,Z4624⟩,⟨⟨(R u24 Z1130 24),(R Z6899 u118 118),(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u102 Z2383 102),Z3460,(R Z4880 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4891 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1171,(R Z6908 u82 82),Z1171,Z1171⟩,(R u102 Z2392 102),Z3496⟩,⟨⟨(R Z375 u40 40),Z5736,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1452,(R (R Z7228 u82 82) u92 92),Z1452,Z1452⟩,(R u113 Z2634 113),Z3764⟩,⟨⟨Z671,Z6132,Z671,Z671⟩,⟨(R Z1762 u100 100),(R Z7703 u118 118),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2966,Z4184⟩,⟨⟨Z949,(R (R Z6486 u92 92) u118 118),Z949,Z949⟩,Z2154,Z3213,Z4648⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5173,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z7025 u118 118),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,(R u108 (R u104 Z2491 104) 108),Z3585⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5849,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u22 Z1502 22),(R Z7254 u82 82),(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2688,Z3860⟩,⟨⟨Z720,(R (R Z6186 u82 82) u92 92),Z720,Z720⟩,⟨(R Z1892 u38 38),Z7765,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u90 Z3011 90),Z4322⟩,⟨⟨Z979,Z6580,Z979,Z979⟩,(R Z2214 u44 44),(R u127 Z3251 127),Z4720⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5310,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1268 90),(R Z7080 u118 118),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2533 113),Z3641⟩,⟨⟨(R u15 Z531 15),(R Z6022 u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1539 90),(R Z7351 u118 118),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u63 Z2815 63),Z3885⟩,⟨⟨(R u79 Z748 79),Z6234,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1999 u40 40),Z7841,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z3094 u44 44),Z4366⟩,⟨⟨Z1064,Z6705,Z1064,Z1064⟩,Z2312,(R u63 Z3270 63),(R Z4805 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5587,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,Z7162,Z1364,Z1364⟩,(R u49 Z2550 49),Z3716⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z6072,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1629,(R Z7649 u92 92),Z1629,Z1629⟩,(R (R Z2907 u88 88) u118 118),(R Z4038 u72 72)⟩,⟨⟨(R u79 Z788 79),Z6410,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2119,(R u127 Z3154 127),Z4504⟩,⟨⟨(R u24 (R u22 Z1087 22) 24),(R Z6828 u92 92),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,Z2358,Z3328,(R Z4846 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4900 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1180 u88 88),(R (R Z6915 u82 82) u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3538⟩,⟨⟨(R u1 Z424 1),Z5743,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,(R Z7238 u82 82),Z1471,Z1471⟩,(R u36 Z2655 36),Z3773⟩,⟨⟨Z695,Z6140,Z695,Z695⟩,⟨(R Z1813 u100 100),Z7735,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2987 u26 26),Z4208⟩,⟨⟨Z966,Z6498,Z966,Z966⟩,(R u108 Z2164 108),(R Z3225 u118 118),Z4664⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5183,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R Z7036 u118 118),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,(R u49 Z2514 49),Z3591⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5869,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u22 Z1509 22),(R (R Z7263 u82 82) u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R Z2698 u100 100),Z3866⟩,⟨⟨(R u15 Z727 15),(R Z6198 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,Z7783,Z1923,Z1923⟩,(R u63 Z3024 63),Z4327⟩,⟨⟨Z984,Z6600,Z984,Z984⟩,(R u108 Z2224 108),(R u127 Z3255 127),(R Z4751 u72 72)⟩⟩,⟨⟨⟨Z141,Z5443,Z141,Z141⟩,⟨Z1287,(R Z7117 u92 92),Z1287,Z1287⟩,(R u113 Z2537 113),Z3658⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6034 u82 82),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7449,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2834 127),(R Z3984 u72 72)⟩,⟨⟨(R u79 Z752 79),(R Z6286 u118 118),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u104 Z2009 104),(R u108 Z3109 108),Z4444⟩,⟨⟨(R Z1072 u86 86),(R Z6729 u118 118),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2326,(R u127 Z3291 127),(R Z4809 u72 72)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z5605,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1389 u92 92),Z7171,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2575 113),Z3722⟩,⟨⟨(R u15 Z621 15),(R Z6096 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z7657 u92 92),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u49 Z2932 49),Z4124⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6434,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2131,(R u127 Z3165 127),Z4532⟩,⟨⟨(R u24 (R u22 Z1091 22) 24),(R Z6846 u118 118),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,Z2367,Z3413,(R Z4852 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5099,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z6935,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3555⟩,⟨⟨(R u65 Z440 65),Z5749,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,(R Z7244 u82 82),Z1482,Z1482⟩,Z2665,Z3830⟩,⟨⟨Z705,(R Z6162 u118 118),Z705,Z705⟩,⟨(R u36 Z1821 36),Z7740,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u90 Z3001 90),Z4232⟩,⟨⟨(R u24 Z971 24),Z6530,(R u24 Z971 24),(R u24 Z971 24)⟩,(R u108 Z2174 108),(R Z3229 u118 118),Z4684⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1202 24),(R Z7043 u82 82),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u113 Z2525 113),Z3613⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z5962 u82 82),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1516,(R Z7279 u82 82),Z1516,Z1516⟩,(R u49 Z2719 49),Z3875⟩,⟨⟨(R u15 Z735 15),(R Z6212 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1959 102),Z7793,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3051 127),Z4344⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z6662,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,(R u108 (R u76 Z2275 76) 108),(R u127 Z3260 127),(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5458,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u90 Z1333 90),Z7133,(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u49 Z2542 49),Z3680⟩,⟨⟨(R u79 Z556 79),Z6042,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7477 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2847 127),(R Z4004 u72 72)⟩,⟨⟨(R u15 Z760 15),Z6310,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u104 (R u102 Z2070 102) 104),Z3124,Z4460⟩,⟨⟨(R u24 (R u22 Z1078 22) 24),(R Z6754 u82 82),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,Z2345,(R u127 Z3295 127),(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5659,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,(R (R Z7186 u82 82) u118 118),Z1401,Z1401⟩,(R u49 Z2598 49),Z3739⟩,⟨⟨(R u79 Z646 79),(R Z6104 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7677 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2947 113),Z4144⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6448,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2136,Z3185,Z4544⟩,⟨⟨(R u22 Z1095 22),Z6880,(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u102 Z2379 102),Z3452,(R Z4856 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5143,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1190 24),(R (R Z6980 u92 92) u118 118),(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R (R Z2475 u40 40) u44 44),Z3578⟩,⟨⟨Z455,Z5834,Z455,Z455⟩,⟨Z1496,(R Z7248 u82 82),Z1496,Z1496⟩,Z2678,Z3848⟩,⟨⟨Z714,(R Z6170 u82 82),Z714,Z714⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z7755,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,Z3005,Z4248⟩,⟨⟨(R u24 Z975 24),(R Z6562 u118 118),(R u24 Z975 24),(R u24 Z975 24)⟩,Z2189,(R u63 Z3247 63),Z4704⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5251,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1262 90),(R Z7049 u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2529 113),Z3620⟩,⟨⟨(R u90 Z502 90),Z5990,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1532 90),(R (R Z7292 u82 82) u118 118),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R Z2750 u118 118),Z3881⟩,⟨⟨(R u79 Z744 79),(R (R Z6226 u82 82) u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z7816,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3071,Z4358⟩,⟨⟨Z1023,Z6672,Z1023,Z1023⟩,(R u108 (R u76 Z2287 76) 108),(R u63 Z3265 63),(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5462,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z7141,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,(R u49 Z2546 49),Z3697⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z6056 u92 92),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1606,(R (R Z7641 u92 92) u118 118),Z1606,Z1606⟩,Z2860,(R Z4024 u72 72)⟩,⟨⟨(R u15 Z767 15),Z6338,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2105,(R u63 Z3140 63),Z4488⟩,⟨⟨(R u22 Z1082 22),(R Z6763 u82 82),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2351,(R u127 Z3300 127),(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5731,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1416 u26 26),(R Z7193 u82 82),(R Z1416 u26 26),(R Z1416 u26 26)⟩,(R u113 Z2623 113),Z3760⟩,⟨⟨(R u79 Z658 79),Z6120,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7689,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2956 113),Z4168⟩,⟨⟨Z939,(R Z6460 u92 92),Z939,Z939⟩,Z2144,Z3198,Z4628⟩,⟨⟨Z1141,(R Z6902 u82 82),Z1141,Z1141⟩,Z2384,Z3488,(R Z4885 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18167 ok18167)
