import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s31590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 9002893904764476096550) (lf 57349)) (node (lf 1319057) (lf 79172353589264) (lf 1319057) (lf 1319057)) (node (lf 1053962173196812426) (lf 9150548925446248644652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135037413930598572) (lf 1062972117002059788) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 109960357789828) (lf 3473785) (lf 8707773037675025088580) (lf 109960357789828)) (node (lf 25841409253391) (lf 1134992876326060056) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241820693) (lf 98963563315252) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 134148203995196) (lf 2023543) (lf 2023543))) (node (node (lf 1187983) (lf 138549404860440) (lf 1187983) (lf 1187983)) (node (lf 65424633258007) (lf 136347495530520) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555817045) (lf 109958679593032) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548161054703836) (lf 7231925392399170682888) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537361555) (lf 109962102210632) (lf 10537361555) (lf 10537361555)) (node (lf 2105529) (lf 1008892084881031196) (lf 2105529) (lf 2105529)) (node (lf 1925283) (lf 1008926169741606996) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 7748515293456293724172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3293523) (lf 828760191998033970) (lf 1204363)) (node (lf 6912663591) (lf 9150359758868735950864) (lf 6912663591) (lf 6912663591)) (node (lf 12322920488879339945998) (lf 9150395804158429397038) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 882796792805621798) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 95668450910254) (lf 13624500363) (lf 13624500363)) (node (lf 11745468561) (lf 900815587817930776) (lf 11745468561) (lf 11745468561)) (node (lf 999917328870719638) (lf 9150548929844295155764) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 990900776048754758) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1117010363385823256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718556749) (lf 9150548940839411433544) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056439) (lf 1062924286098374664) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115943859833552900) (lf 8265123215508996046876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 9150593986731289870426) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 6789167512429386874900) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3375457) (lf 9002956961756329164850) (lf 565253)) (node (lf 58827831877675) (lf 9297969740255699828752) (lf 58827831877675) (lf 58827831877675)) (node (lf 15034073232) (lf 963865983540953134) (lf 15034073232) (lf 15034073232)) (node (lf 16443662547) (lf 1099000916034355242) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743109) (lf 981874338628845584) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 981883680853491736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510256153) (lf 1116992771199696950) (lf 6510256153) (lf 6510256153)) (node (lf 16980599019) (lf 1099000919389798492) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371656237060) (lf 819750800632234030) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33539064487979) (lf 774704903452196892) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944732) (lf 7516880972) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105597) (lf 7231790286609372577804) (lf 2105597) (lf 2105597))) (node (node (lf 990879889489035404) (lf 1008923975214694486) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023109831) (lf 810742498443296812) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644882660) (lf 1004403881100640264) (lf 16644882660) (lf 16644882660)) (node (lf 3522863) (lf 1098959680723976212) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 945863679390810172) (lf 13355835527)) (node (lf 4094009387) (lf 79172354080784) (lf 4094009387) (lf 4094009387)) (node (lf 133605361344659) (lf 9150404814656219037748) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434528969722038816768052) (lf 909828286174543928) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956875) (lf 109964249595928) (lf 9731956875) (lf 9731956875)) (node (lf 7852236853) (lf 1135009369000722456) (lf 7852236853) (lf 7852236853)) (node (lf 104576584825608357357895706) (lf 1135009369000869946) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 7231790284410349322248) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 9150395794262824747036) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 1135020364117213262) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 7748398199865981878284) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 136350381572208) (lf 1269911) (lf 1269911)) (node (lf 13490495625) (lf 981879282807177260) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 747674510333100044) (lf 16846250155) (lf 16846250155)) (node (lf 3326269) (lf 765703200144965670) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 9003074048749571244070) (lf 155655)) (node (lf 1400995) (lf 6641530507245635469328) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1008900882047959084) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371768492) (lf 81370236289044) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 2885787659) (lf 3375485) (lf 9002956971651933814852) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 900814488306286616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 7896134304032744914996) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986798647) (lf 909834883244310596) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 810737553593761820) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 1008919572671741976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294605) (lf 7896134315027861192776) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 7231952413996934955016) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 1117002671837872200) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 927827290783072284) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1117015860944044116) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 7748542315054057996300) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3211609) (lf 909824986230259762) (lf 1597587)) (node (lf 1035927981531652258) (lf 783705505637187600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893197967) (lf 837765193840148526) (lf 13893197967) (lf 13893197967)) (node (lf 202317723713644) (lf 990883183862710310) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 963865983540641816) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 9150593965840568942644) (lf 6510272597) (lf 6510272597)) (node (lf 136905775554745) (lf 945866978798223434) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 900814494413422636) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 1117012562409111576) (lf 3825655833) (lf 3825655833)) (node (lf 105181121531399715726983244) (lf 9150593976835685220424) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023647) (lf 8707745983091911983112) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 113262784806990) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 9298275991627431346204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958119) (lf 9298276029010826690656) (lf 1958119) (lf 1958119)) (node (lf 3309861) (lf 6789203541226405904404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1062950674377441336) (lf 10000375941)) (node (lf 10994736874783114616842) (lf 7600959357463881646096) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 63228026200147) (lf 1116988373153251374) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 882803389875388466) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 1116999919636250640) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825639475) (lf 1135006070465789976) (lf 3825639475) (lf 3825639475)) (node (lf 8120967241) (lf 1008906378532257846) (lf 8120967241) (lf 8120967241)) (node (lf 16846315707) (lf 6124949611188743929864) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 107214061338670) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 9150359765465805717532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1008926169741606988) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 9002677717688710758412) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 1117010366271782998) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 8264961094718503436332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16644866248) (lf 891787499385962504) (lf 16644866248) (lf 16644866248)) (node (lf 3359031) (lf 8707745989688981749780) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 909835981346619452) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 9150548910053085855760) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970752647314) (lf 8264979113515059462196) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641320629) (lf 1004423675531460664) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706443) (lf 13086916632) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 963880277192015896) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 1135009369000935482) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 6272640657369000624136) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870385950048390) (lf 1008906383028650038) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860061) (lf 8264961085922410414108) (lf 68723570860061) (lf 68723570860061)) (node (lf 13060808272824844976194) (lf 981897975981359182) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3244301) (lf 7231925394598193938444) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 702640708586242064) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 927836086876094508) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 1004403881369075724) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 7231925408891845099558) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 7231952432688632627242) (lf 1138821)) (node (lf 827437) (lf 8264843985735028801552) (lf 827437) (lf 827437)) (node (lf 59929625468997) (lf 1135001672419770412) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 891794096455729172) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3506557) (lf 8707773038774536716358) (lf 9597722763)) (node (lf 16040452267) (lf 963864884028997656) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 963869282075836468) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 990899676537126980) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 89620667269148) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 117653516222488) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398229021) (lf 981894675970031688) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007711) (lf 8117396129536604045320) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 117660831105100) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 927827292662120476) (lf 1663171) (lf 1663171)) (node (lf 958565) (lf 1135043453861691476) (lf 958565) (lf 958565)) (node (lf 3473693) (lf 8707809035685718540300) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 7305793456577180106802) (lf 1409359877)) (node (lf 466983) (lf 6715425569931664982032) (lf 466983) (lf 466983)) (node (lf 8781650092016033906830) (lf 9298059828740921819182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 93464864194602) (lf 1990771) (lf 1990771))) (node (node (lf 80999653353768227677749252) (lf 819744752043212816) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11289920813158069854226) (lf 1116988373152940056) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 6510272585) (lf 9298276004821570879540) (lf 6510272585) (lf 6510272585)) (node (lf 16712114361) (lf 1098989367538212938) (lf 16712114361) (lf 16712114361))) (node (node (lf 15944596496389) (lf 94568939421740) (lf 15944596496389) (lf 15944596496389)) (node (lf 8120639541) (lf 1135030259721961496) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 113255335444556) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 8707773004689676255240) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 119859854393428) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768226848834) (lf 6715425585324827770924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 666607518017028104) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 828743699323617300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8707746009480191049784) (lf 1105927)) (node (lf 129205167038635) (lf 9298059812248247402512) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020456222141603906) (lf 1116988373153480750) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 1062972119552196658) (lf 2007157) (lf 2007157))) (node (node (lf 774704907479523460) (lf 94568939094040) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3557187605) (lf 1008906378532012056) (lf 3557187605) (lf 3557187605)) (node (lf 12691900407449786155080) (lf 8265123229802647207990) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9298289549712696230074) (lf 7231754255613330292744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703364) (lf 1135002774548742190) (lf 98966516703364) (lf 98966516703364)) (node (lf 138001260109979) (lf 783712102706954268) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 1117015860944044108) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 747674507984289804) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 119857707090010) (lf 778263) (lf 778263)) (node (lf 40136939708425) (lf 900814489111822380) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 1004418174752014344) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 8707773011286746021908) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 1098993765584617532) (lf 40133852274697)) (node (lf 7315234829) (lf 810733698323546136) (lf 7315234829) (lf 7315234829)) (node (lf 7852433491) (lf 8043681235024925491252) (lf 7852433491) (lf 7852433491)) (node (lf 136905641205941) (lf 1099000916973879352) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 119859854393368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101167217918100) (lf 1117002666804314136) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407855771) (lf 9150593969139103825978) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719085) (lf 8707610875103090622472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214797321) (lf 1135007172595253302) (lf 2214797321) (lf 2214797321)) (node (lf 68723570745373) (lf 7600959364060951412764) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 9298167932724164952142) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 8707691942095406694412) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 819734300642705424) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 963864884029325356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630630956) (lf 891789698409218060) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342661) (lf 828753594928267302) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1062942977796046890) (lf 1138823)) (node (lf 1368103) (lf 774698306382430224) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 7600869301964008489006) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943823) (lf 1062930883168428052) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3408255) (lf 9003002015344788996178) (lf 11476787339)) (node (lf 131403384971431) (lf 1116987273641295896) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 1116991671688134708) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 1098986069003329604) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 89620667564060) (lf 5570453523) (lf 5570453523)) (node (lf 828762948696850582) (lf 136347495596056) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555767837) (lf 1135017065582329928) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 891787497708158984) (lf 2105595) (lf 2105595))) (node (node (lf 18143888187405) (lf 136350381572172) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 85769423847452) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876165) (lf 9298167937122211463254) (lf 1876165) (lf 1876165)) (node (lf 3408159) (lf 6789149498030877360148) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106501) (lf 3244381) (lf 8707746006181656166450) (lf 106501)) (node (lf 162731479318536) (lf 810727103401459728) (lf 162731479318536) (lf 162731479318536)) (node (lf 15101141137) (lf 95665028431918) (lf 15101141137) (lf 15101141137)) (node (lf 7852679219) (lf 990885382885965866) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017453136398098436) (lf 89619862028304) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 133602945179827) (lf 98961147199512) (lf 133602945179827) (lf 133602945179827)) (node (lf 5839069209) (lf 8265042165009354391606) (lf 5839069209) (lf 5839069209)) (node (lf 8389615707) (lf 1099000918718709842) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801187861) (lf 94568939651116) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 6641602571436743295004) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295962) (lf 1117005965339246668) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034785) (lf 9003074032256896827400) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117288054694580748428) (lf 13087146068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 7600869300864496861228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 765686709819359240) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 8707691946493453205524) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 8707854095871248138296) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 927820693713305616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222074355730) (lf 819754093865517108) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 882806688410271800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154255887) (lf 100066497314840) (lf 3154255887) (lf 3154255887)) (node (lf 3825639445) (lf 102260219002904) (lf 3825639445) (lf 3825639445)) (node (lf 1794139) (lf 1116992771199991862) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 6272559592575707807752) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 1008905283517022260) (lf 3691175955) (lf 3691175955)) (node (lf 137451504287898) (lf 810733699934355484) (lf 137451504287898) (lf 137451504287898)) (node (lf 17248821469) (lf 963883575726997582) (lf 17248821469) (lf 17248821469)) (node (lf 3326211) (lf 9002758782482003574796) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 1135026965952036954) (lf 1319067) (lf 1319067)) (node (lf 1646791) (lf 9150485875051465343020) (lf 1646791) (lf 1646791)) (node (lf 15906726059) (lf 1062972116733624328) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 9002956945263654748180) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110510650499207) (lf 3375481) (lf 8707755023276515573828) (lf 110510650499207)) (node (lf 130303739125901) (lf 981870486713761816) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 9298059832039456702516) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863540) (lf 122609640030268) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971784716) (lf 7516741656) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134152768102548) (lf 117653516156952) (lf 134152768102548) (lf 134152768102548)) (node (lf 9224371956933029675162) (lf 109956800544840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 7231889363602151653384) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 1008908582051905594) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 8265042150715703230492) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 1008923970718318676) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 1062926485121630220) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 79170474541072) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 1116987273641623596) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623227781164) (lf 945832893937762316) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3260743) (lf 1062940778772791334) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 8707773021182350671910) (lf 90117)) (node (lf 15100813457) (lf 1116971880478343184) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 8265123224305089069100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307833233580) (lf 1098955282677751820) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 109960827576454) (lf 3506553) (lf 9002920942854914785348) (lf 109960827576454)) (node (lf 61026049810471) (lf 783720896249823256) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433477) (lf 1116991671688069172) (lf 7852433477) (lf 7852433477)) (node (lf 8121147479) (lf 134155384815676) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 138551552344088) (lf 9731940489) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 138546787221528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555817037) (lf 1117002666804346952) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609204256988) (lf 7305712368694143107080) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10537361547) (lf 109964249694280) (lf 10537361547) (lf 10537361547)) (node (lf 17181376672) (lf 85769423781916) (lf 17181376672) (lf 17181376672)) (node (lf 1990851) (lf 119854284357716) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 8117450174931155845132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3342675) (lf 7231952437086679138354) (lf 1335435)) (node (lf 100617059360903) (lf 9297933711458680799248) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 9297969756748374245422) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1076488969238724782) (lf 1004410480183771174) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7453250302387237781643) (lf 123156241842243) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433745) (lf 95662612267032) (lf 1433745) (lf 1433745)) (node (lf 1108007568553951382) (lf 9150566944242804670516) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131065) (lf 1004423676470984774) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1135024762163740696) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 9298122893429356281928) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056431) (lf 1098953083654209544) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 1008919577168183374) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357748953282) (lf 1008892085954936860) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449927751) (lf 9298167939321234718810) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 765693304540315668) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9003001997752602951730) (lf 9463472261)) (node (lf 32438747488267) (lf 819734302656217104) (lf 32438747488267) (lf 32438747488267)) (node (lf 15034024080) (lf 981880382318870574) (lf 15034024080) (lf 15034024080)) (node (lf 16443662515) (lf 1004403883919212594) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293082253) (lf 1008895936393117712) (lf 95118293082253) (lf 95118293082253)) (node (lf 8929061900174174208146) (lf 1008905279020367896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120868937) (lf 8265069186607118663734) (lf 8120868937) (lf 8120868937)) (node (lf 16980599003) (lf 1099008059235991647) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626131) (lf 837765199141748782) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064422427) (lf 7895981168451274506268) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553499295900) (lf 136347495596108) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 1008923977362178134) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 9150395803058917769260) (lf 118211393151111) (lf 118211393151111)) (node (lf 15436906696) (lf 122604673794056) (lf 15436906696) (lf 15436906696)) (node (lf 3162419) (lf 7453367392674450538516) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 990899676335603772) (lf 11208417415)) (node (lf 3020251149) (lf 1116971880478834704) (lf 3020251149) (lf 3020251149)) (node (lf 1089990970954113218) (lf 9297978767246163886132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676543674628493180980) (lf 945857083193573432) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956871) (lf 10939367448) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 109956263641112) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 8265069188806141919290) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 8117233999950018412552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 100066497495094) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 9297969746852769595420) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 8043744299713359953998) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 8707628891700623392780) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 136352529055856) (lf 1269903) (lf 1269903)) (node (lf 13490495625) (lf 1008900880974053420) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 765688908842614796) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 7231889380094826070054) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 7231925411090868355114) (lf 155659)) (node (lf 1466531) (lf 702640711807500304) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 9150593961442522431532) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 122605479100436) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3391869) (lf 8707854102468317904964) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 94563100622872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 8265069185507607035956) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1004413780731969604) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 819744752848519196) (lf 1187981) (lf 1187981)) (node (lf 101717107957927) (lf 113257214492696) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 8043708267617806041160) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 7305739390291907379208) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 113260637044812) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 7896134290838605381660) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1135030259721961556) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 8117477196528920117260) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 990889780730888242) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8264925050528321617936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 8264979110216524578862) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723052) (lf 1004423674323501094) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42333143965709) (lf 774708755769425936) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 981880382318559256) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839167561) (lf 9298167918430513791028) (lf 5839167561) (lf 5839167561)) (node (lf 16712130745) (lf 990902975072010314) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 900827139401121836) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 1135026961187029016) (lf 8120639543) (lf 8120639543)) (node (lf 105180088500219139439820828) (lf 9298167929425630068808) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1958111) (lf 9002893888271801679880) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 1117005970372755534) (lf 121506572230805) (lf 121506572230805)) (node (lf 125357547602052) (lf 6641611587432091074604) (lf 125357547602052) (lf 125357547602052)) (node (lf 2023655) (lf 1135043453861691504) (lf 2023655) (lf 2023655)) (node (lf 3326245) (lf 801722101559345172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 1098979471933276216) (lf 13221601413)) (node (lf 10994736881380184383498) (lf 900799095949033488) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 50033483997203) (lf 1135002771931168814) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 1004410480989077554) (lf 16846315699) (lf 16846315699))) (node (node (lf 774698310208405636) (lf 1134996725959720976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094074931) (lf 100060658843672) (lf 4094074931) (lf 4094074931)) (node (lf 6510157849) (lf 100063075008566) (lf 6510157849) (lf 6510157849)) (node (lf 16846250203) (lf 6272523563778688778248) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966516703378) (lf 963865988708352046) (lf 98966516703378) (lf 98966516703378)) (node (lf 94905178124558541550600218) (lf 9297933718055750565916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 119854284357708) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 6272640659568023879692) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 1117010368419266646) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 837764094328520748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1004411577682149384) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 9002893894868871446548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3506545) (lf 990902974870536252) (lf 1122313)) (node (lf 59926403964941) (lf 8265123208911926280208) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 9150422829054728552500) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 1062950674377728056) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 117658683621400) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025331) (lf 981894675969933336) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 8265105217603160948794) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 6567788562548890320904) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910037) (lf 100066497790006) (lf 1677910037) (lf 1677910037)) (node (lf 33538661785629) (lf 837755297698627612) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 9298140911126400680014) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 9002812825677532119052) (lf 3293453) (lf 3293453))) (node (node (lf 999887088542466190) (lf 774698303697911824) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 50032947060747) (lf 8265069181109560524844) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930605) (lf 76972189777932) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 7453286337776762372134) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 8117396148228301717546) (lf 1204357)) (node (lf 434181) (lf 6641602564839673528336) (lf 434181) (lf 434181)) (node (lf 51132458639373) (lf 9298276000423524368428) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 909808494965243924) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3539325) (lf 8707809069770579001418) (lf 10403029131)) (node (lf 11745419407) (lf 981879282806915096) (lf 11745419407) (lf 11745419407)) (node (lf 5839151175) (lf 981883680853753908) (lf 5839151175) (lf 5839151175)) (node (lf 16712130743) (lf 1004423676336767044) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 107212853379100) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 119852807913496) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 1008916274136907848) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 8707691939896383438856) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 119857706909772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 9298086840443081441308) (lf 1728707) (lf 1728707)) (node (lf 827461) (lf 8265123247394833252438) (lf 827461) (lf 827461)) (node (lf 3490077) (lf 9002956940865608237068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73733) (lf 3391835) (lf 7453367409167124955186) (lf 73733)) (node (lf 319497) (lf 7379508356586416799760) (lf 319497) (lf 319497)) (node (lf 15101190345) (lf 927837185985052718) (lf 15101190345) (lf 15101190345)) (node (lf 7986913395) (lf 882798991828877354) (lf 7986913395) (lf 7986913395))) (node (node (lf 81000834017446539126980612) (lf 837759150552727568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289920815357093109778) (lf 1135002771930857496) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8120967255) (lf 837769591886659638) (lf 8120967255) (lf 8120967255)) (node (lf 17249018041) (lf 990907373118521426) (lf 17249018041) (lf 17249018041))) (node (node (lf 29139004497941) (lf 963864889196724268) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 136347495825432) (lf 8120639513) (lf 8120639513)) (node (lf 123709890977949) (lf 963883575726948428) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 9002920909869565952008) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682637) (lf 123158389325908) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 6862999537914772619308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 1004384089891045384) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 7231952420594004721684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 9002893914660080746552) (lf 4764803079)) (node (lf 102816082649227) (lf 79170474967056) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 9298276001523035996206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 1099000916571226162) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 107213926793240) (lf 1171471) (lf 1171471)) (node (lf 7852171315) (lf 1116992771199516696) (lf 7852171315) (lf 7852171315)) (node (lf 12691792315561036808216) (lf 1008906379606097974) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2072701) (lf 7453115184498247565320) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 819754099167117364) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 8264925057125391384604) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827023) (lf 1135030259721961548) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 7231871351402665394188) (lf 3285391) (lf 3285391))) (node (node (lf 516111) (lf 119859854573658) (lf 516111) (lf 516111)) (node (lf 4899528713) (lf 7896107278036934131756) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 990866691188293640) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 9002920916466635718676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899086345) (lf 3309941) (lf 1062970465587003452) (lf 4899086345)) (node (lf 59927477723149) (lf 900805692213133336) (lf 59927477723149) (lf 59927477723149)) (node (lf 5704933397) (lf 8265042163909842763828) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461493) (lf 107758515421244) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187857) (lf 123156241842200) (lf 1187857) (lf 1187857)) (node (lf 134152768102578) (lf 1135017065582231576) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407790235) (lf 9298167921729048674362) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719069) (lf 9002758780282980319240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3825410057) (lf 102265520750650) (lf 3825410057) (lf 3825410057)) (node (lf 11658900734477227950124) (lf 900805693018800156) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1876131) (lf 1117005965339525198) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 882782497342455820) (lf 3440913) (lf 3440913))) (node (node (lf 6509830173) (lf 900799095143333904) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233316286277107722) (lf 981879282807242796) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016382146554406048989228) (lf 909804095509356556) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162439) (lf 8707691956389057855526) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 7453367404769078444074) (lf 1204359)) (node (lf 3691372583) (lf 8043555114444149587984) (lf 3691372583) (lf 3691372583)) (node (lf 12249124504285601153036) (lf 810743596075876398) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 1099000914557960212) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3473791) (lf 9003074072938827055186) (lf 13624270987)) (node (lf 131403384971407) (lf 1135001672419213336) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 1135006070466052148) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1099000917779185732) (lf 16577781943) (lf 16577781943))) (node (node (lf 82814444134824463330082835) (lf 1116982328255512604) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986675685277862) (lf 138546787287064) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057741) (lf 8043744296414825070664) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105591) (lf 909801896486076424) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 136352529055820) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926090784102505085681668) (lf 1116978477548601372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 1117010363386036310) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 747678906030800916) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 9002893911361545863218) (lf 4630618117)) (node (lf 1400875) (lf 8264952072126085890064) (lf 1400875) (lf 1400875)) (node (lf 15034073288) (lf 1116988373153185838) (lf 15034073288) (lf 15034073288)) (node (lf 7718199347) (lf 1004423674591936554) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 107212048072720) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816485367955) (lf 927840484519739416) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120885273) (lf 9298059833138968330294) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 1062970465587028060) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371656237074) (lf 1116987276527599660) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16711622837) (lf 7379472334386467536924) (lf 16711622837) (lf 16711622837)) (node (lf 123160135155868) (lf 117653516222540) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657969249) (lf 6124985642184786214924) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 136352529055828) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393167559) (lf 810742496564248620) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711999689) (lf 801715506838388744) (lf 16711999689) (lf 16711999689)) (node (lf 3440943) (lf 9002839851673342902292) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208302727) (lf 3260781) (lf 9003002001051137835064) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 7896134284241535614992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 7896026217641687826484) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 1004410481391730744) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301739535) (lf 107214597963800) (lf 5301739535) (lf 5301739535)) (node (lf 7852204085) (lf 1008908577555300376) (lf 7852204085) (lf 7852204085)) (node (lf 51133398278219) (lf 9298276005921082507318) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 6567707497755597504520) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175943) (lf 98966986162228) (lf 3691175943) (lf 3691175943)) (node (lf 137451504222362) (lf 810733700471226396) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101304993) (lf 981897974504915022) (lf 15101304993) (lf 15101304993)) (node (lf 3482023) (lf 6789167508031340363788) (lf 3482023) (lf 3482023))) (node (node (lf 1319063) (lf 1117015863829921888) (lf 1319063) (lf 1319063)) (node (lf 13490512009) (lf 9298059827641410191404) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1098953083654496264) (lf 16040943819) (lf 16040943819)) (node (lf 3178813) (lf 9003001981259928535060) (lf 3178813) (lf 3178813)))) (node (node (node (lf 79174032212100) (lf 3408249) (lf 9002902928456405270596) (lf 79174032212100)) (node (lf 15906218125) (lf 1008892084880637976) (lf 15906218125) (lf 15906218125)) (node (lf 64327135158293) (lf 927840484519936052) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498612) (lf 120952655151164) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971784712) (lf 13087146008) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 119852807847960) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 963880277192048712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975724) (lf 8707628889501600137224) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107144219) (lf 102265521045562) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 927827290380402716) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 117655261069396) (lf 1892515) (lf 1892515)) (node (lf 3424531) (lf 1098955282677465100) (lf 3424531) (lf 3424531))) (node (node (lf 10805813393) (lf 963849490866044944) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212802) (lf 1135001672419541036) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104127639725) (lf 990868890211549196) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293511) (lf 1098969576328626214) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 9002920926362240368678) (lf 155653)) (node (lf 1843361) (lf 1134986279256260624) (lf 1843361) (lf 1843361)) (node (lf 51132458688581) (lf 981879284283686956) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817644) (lf 828743701672427540) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 109960827576452) (lf 3187075) (lf 8117513256112264724548) (lf 109960827576452)) (node (lf 11142112669538808283150) (lf 810742494416699416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5704818709) (lf 1135006070465986612) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 891820484734795844) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 774708756574732316) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 113255335444504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 1135017065582264392) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 9002812823478508863496) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 963880284506996808) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 1116978477548535836) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1135026961187029076) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 8707745985290935238668) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3424599) (lf 9002839868166017318962) (lf 1597579)) (node (lf 127005875364007) (lf 6641611572038928285712) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 819750795330633774) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 909818390569893926) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1155085) (lf 89619861536784) (lf 1155085) (lf 1155085)) (node (lf 1417361) (lf 927837185984806936) (lf 1417361) (lf 1417361)) (node (lf 1108007568553853078) (lf 9298140896832749518900) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 1062958370959122502) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1008926169741606936) (lf 3825655861) (lf 3825655861)) (node (lf 68725718556701) (lf 8265123239698251857992) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 7453367386077380771848) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 109964384813188) (lf 9150593952646429409308) (lf 109964384813188) (lf 109964384813188)) (node (lf 6912794663) (lf 1117015860944175200) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 8707628896098669903892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 9003074055346641010738) (lf 10000343173)) (node (lf 58827831894059) (lf 837748701165731856) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 1008901980485746734) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 122607492366386) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 89619862257680) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929061901273685835922) (lf 98963563118616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704851481) (lf 963870381587464246) (lf 5704851481) (lf 5704851481)) (node (lf 16980598971) (lf 1099008066416705644) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626117) (lf 95668450983982) (lf 99516339626117) (lf 99516339626117)) (node (lf 32439015923739) (lf 8264916049926136627228) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 138546787287116) (lf 794719) (lf 794719)) (node (lf 2105593) (lf 7748299120674179547148) (lf 2105593) (lf 2105593))) (node (node (lf 270351) (lf 117658683834454) (lf 270351) (lf 270351)) (node (lf 8486466157489772093634) (lf 9297969755648862617644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136354878750920) (lf 882780300131205128) (lf 136354878750920) (lf 136354878750920)) (node (lf 3326259) (lf 7748515297854340235284) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 1062957271447273532) (lf 13355901063)) (node (lf 7315234859) (lf 1134986279256752144) (lf 7315234859) (lf 7315234859)) (node (lf 981902380672499858) (lf 7379535397975390371892) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187076642734132) (lf 1004418177973239864) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892722831) (lf 13086851096) (lf 13892722831) (lf 13892722831)) (node (lf 7852171285) (lf 927851479636181016) (lf 7852171285) (lf 7852171285)) (node (lf 138003542139091) (lf 1008908577555513402) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 8707529810309797806088) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 107214598209590) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 819740899189112860) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 8265105228598277226574) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 9002776796880513089548) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 138549404860528) (lf 1826971) (lf 1826971)) (node (lf 1646729) (lf 94565516804140) (lf 1646729) (lf 1646729)) (node (lf 1941613) (lf 801717705861644300) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 8707628905994274553894) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490125) (lf 9002812842170206535722) (lf 9518817189505810874372)) (node (lf 434221) (lf 7600761199080276983824) (lf 434221) (lf 434221)) (node (lf 51132458688525) (lf 9298167914032467279916) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 882786897200971796) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885902347) (lf 3416479) (lf 9003002007648207601732) (lf 2885902347)) (node (lf 11745452199) (lf 927836086473162776) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 9150512901047276126260) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 945863680263340100) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187977) (lf 837759151358033948) (lf 1187977) (lf 1187977)) (node (lf 101717107957911) (lf 1117005965339246616) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 8265069196502723313736) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 7453313342881852227592) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 10939433036) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 8043708243428550230044) (lf 1614019) (lf 1614019)) (node (lf 893029) (lf 136347495825492) (lf 893029) (lf 893029)) (node (lf 3391773) (lf 8707773006888699510796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3293529) (lf 1062947375842558002) (lf 1089541)) (node (lf 1035927981061849222) (lf 783705507516235792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165199) (lf 900815588086579246) (lf 13893165199) (lf 13893165199)) (node (lf 202318730371182) (lf 1098969576328912934) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 42334217707533) (lf 783715955024183312) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284424723) (lf 1008901980485435416) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120885333) (lf 1116991671688364084) (lf 8120885333) (lf 8120885333)) (node (lf 17249018101) (lf 1004423676739420234) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161436819) (lf 94568939356204) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 123152819290136) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121531399715726983196) (lf 1117002666804641864) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153058960071049438) (lf 8707754990291166740488) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 121506572230797) (lf 1135020368882270286) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 783720898799976492) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 630578720997998600) (lf 1892551) (lf 1892551)) (node (lf 3375401) (lf 7231925398996240449556) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 102816082665643) (lf 7896107262643771342864) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227623530515) (lf 1008901981559586862) (lf 63227623530515) (lf 63227623530515)) (node (lf 16309182643) (lf 891810589130145842) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907479523466) (lf 89620666875928) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538661834773) (lf 100061195714584) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967193) (lf 1135007169977679926) (lf 8120967193) (lf 8120967193)) (node (lf 16846250171) (lf 6789032397843495747592) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966046916740) (lf 1008901984982138926) (lf 98966046916740) (lf 98966046916740)) (node (lf 102816351084699) (lf 6641611578635998052380) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 1135026961187029068) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 6567788564747913576460) (lf 3195139) (lf 3195139))) (node (node (lf 778267) (lf 1135024764781297750) (lf 778267) (lf 778267)) (node (lf 1646665) (lf 8264979109117012951084) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 909801897895477256) (lf 7315742795) (lf 7315742795)) (node (lf 3473719) (lf 9002902902068126203924) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1140924421) (lf 3539313) (lf 1062960569982206012) (lf 1140924421)) (node (lf 4094009357) (lf 774704900767711256) (lf 4094009357) (lf 4094009357)) (node (lf 6241820755) (lf 900818886621462580) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028069) (lf 1062972119954849848) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 117660831105048) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573461) (lf 1008916274136809496) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 8265123232001670463546) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 6789149491433807593480) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1677893641) (lf 1116992774085738550) (lf 1677893641) (lf 1677893641)) (node (lf 68723570810925) (lf 8264979100320919928860) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 1008919573745631310) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 828739301277106188) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 783705503086870544) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918146) (lf 927836088755142700) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722466349) (lf 882782499154460684) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 8707664934791293583398) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 8707691958588081111082) (lf 1335429)) (node (lf 827445) (lf 7379472327789397770256) (lf 827445) (lf 827445)) (node (lf 59928551661581) (lf 7379508373079091216430) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 945837291984273428) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 3359103) (lf 8707854105766852788298) (lf 11476770955)) (node (lf 16040452263) (lf 1008900880973791256) (lf 16040452263) (lf 16040452263)) (node (lf 5839052823) (lf 1008905279020630068) (lf 5839052823) (lf 5839052823)) (node (lf 16577880279) (lf 1062957271447494724) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 123151745450008) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767885) (lf 109958679658568) (lf 53332555767885) (lf 53332555767885)) (node (lf 909407) (lf 9002839845076273135624) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 123156241842252) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 963856087936303132) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 1008923971792142422) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 8707854071681992327180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7748515314347014651954) (lf 4630585349)) (node (lf 3825524745) (lf 810727102864588816) (lf 3825524745) (lf 3825524745)) (node (lf 13893181585) (lf 95663149383726) (lf 13893181585) (lf 13893181585)) (node (lf 8255348851) (lf 891806191083634730) (lf 8255348851) (lf 8255348851))) (node (node (lf 81000834017453136398098442) (lf 89619861962768) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816619602099) (lf 819754091852234776) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510272537) (lf 8264979114614571089974) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284664) (lf 1062964968028889170) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190542357) (lf 981879287706239020) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 138546787516440) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766813) (lf 981897974504865868) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 8707809033486695284744) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 10939662420) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 7379508371979579588652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 747672311309844488) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 7305739396888977145876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3539303) (lf 8707809059874974351416) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 981863889644388368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 7379517383576880857140) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 101161445589048) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973579) (lf 95668450738200) (lf 1140973579) (lf 1140973579)) (node (lf 64324987412501) (lf 1135007169977434136) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449786155032) (lf 9150593966940080570422) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 68727732084797) (lf 8707493781512778776584) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691192343) (lf 837768497676632116) (lf 3691192343) (lf 3691192343)) (node (lf 102816283967642) (lf 6715425576528734748700) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 136347495825484) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 7453232280287582666764) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 1117012565295038554) (lf 778255) (lf 778255)) (node (lf 4899512329) (lf 8265042159511796252716) (lf 4899512329) (lf 4899512329)) (node (lf 16846266603) (lf 1004423672310235144) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 8117513229723985657876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899151881) (lf 3342709) (lf 1098999263142838332) (lf 4899151881)) (node (lf 11611234445) (lf 85767007469592) (lf 11611234445) (lf 11611234445)) (node (lf 51132995625029) (lf 900818889037381684) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 108858027065404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035172900632860393480) (lf 123158389325848) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098979476296319124) (lf 113254932774936) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675210) (lf 1116994970223247418) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 6789167505832317108232) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84626873552489231146975240) (lf 107214866645050) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 95509714816837451367415836) (lf 7896107269240841109532) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925351) (lf 9298276019115222040654) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 909804095509331980) (lf 3457297) (lf 3457297))) (node (node (lf 2214797329) (lf 79169937670160) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 1008900880974118956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630434348) (lf 909804096918732812) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3211591) (lf 9002839861568947552294) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 8707746001783609655338) (lf 1335431)) (node (lf 3154436103) (lf 8264916043329066860560) (lf 3154436103) (lf 3154436103)) (node (lf 12249124504285601103884) (lf 8264952088618760306734) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911055) (lf 801731999512805414) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3506559) (lf 9003074078436385194076) (lf 11476885643)) (node (lf 1071952929991475342) (lf 810743593928343576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164759) (lf 8265105214304626065460) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 909835982755938374) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 1008923970718318616) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555702301) (lf 8265105225299742343240) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105583) (lf 945830694041911304) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 138549404860492) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 1134992876326518812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 9298276023513268551766) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 7231871355800711905300) (lf 3473695) (lf 3473695)))) (node (node (node (lf 172037) (lf 3342685) (lf 9002902918560800620594) (lf 172037)) (node (lf 32438747504683) (lf 810727105280507920) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159128375440) (lf 927837186387722286) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577896691) (lf 1062942977796333610) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743115) (lf 963859940119330832) (lf 95117487743115) (lf 95117487743115)) (node (lf 6863008549520194945170) (lf 98961684070424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510256201) (lf 100061195894838) (lf 6510256201) (lf 6510256201)) (node (lf 8255135803) (lf 1062972122370768988) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840614172431630340) (lf 1135001675037114412) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136351858475188) (lf 774704902915325980) (lf 136351858475188) (lf 136351858475188)) (node (lf 1135030266232520860) (lf 119852807913548) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050873) (lf 6789068428839538032652) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489084556) (lf 138551552344148) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023060679) (lf 7896017206044386557996) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711983305) (lf 1004400582565707784) (lf 16711983305) (lf 16711983305)) (node (lf 3457327) (lf 882786895388966932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 9003074058645175894072) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 963849490866536464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 8264961099116549947444) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389300) (lf 891813887665029176) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154239495) (lf 102265520603160) (lf 3154239495) (lf 3154239495)) (node (lf 64325255864341) (lf 102262098051096) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961290) (lf 7896107285733515526202) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 6789068426640514777096) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 1116991671687995444) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 8264952078723155656732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214564941984) (lf 1008919572671791182) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3383707) (lf 765688906493804556) (lf 3383707) (lf 3383707))) (node (node (lf 1319055) (lf 1117015865977405536) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 927836086473424940) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1099000913752653832) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 9003074038853966594068) (lf 3277117) (lf 3277117)))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 7748542345840383574084) (lf 900799099506311300)) (node (lf 129753983303820) (lf 85769423388696) (lf 129753983303820) (lf 129753983303820)) (node (lf 6241820741) (lf 98961684267060) (lf 6241820741) (lf 6241820741)) (node (lf 1135041812513980596) (lf 122610311200828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971768328) (lf 136350381572120) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 123151745384472) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 981894675969966152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 6789203534629336137736) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644179) (lf 1116994973108994106) (lf 3959644179) (lf 3959644179)) (node (lf 516143) (lf 85767544733724) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1117010363385823316) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 7305793435686459179020) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 981863889643962384) (lf 1319069) (lf 1319069)) (node (lf 981897982089117834) (lf 8265105209906579554348) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104127590573) (lf 1004423672578670604) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342663) (lf 7453367402570055188518) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3293515) (lf 9002956955159259398182) (lf 90119)) (node (lf 1368227) (lf 6346382602065745772560) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 9298140892434703007788) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598572) (lf 1004403881905946644) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1138699) (lf 3219847) (lf 8707809066472044118084) (lf 1138699)) (node (lf 11142328850567594852390) (lf 819749693805658136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852433429) (lf 927840484922605620) (lf 7852433429) (lf 7852433429)) (node (lf 7986896951) (lf 1004411581708681284) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805715085) (lf 783715955829489692) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 981897974504865816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 927851480038883400) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 828737102253850632) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 1008916278633300040) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 1134992876326453276) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 123152819290196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 9002893890470824935436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3178841) (lf 882803388063383602) (lf 1335443)) (node (lf 819750800901554310) (lf 783705505100316688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 8264961095818015064110) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723052) (lf 945847187588923430) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42332338626571) (lf 107212047581200) (lf 42332338626571) (lf 42332338626571)) (node (lf 11678351504) (lf 95663149137944) (lf 11678351504) (lf 11678351504)) (node (lf 9076798001593970114710) (lf 1008905280094470196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130805) (lf 1098987168514957382) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161207443) (lf 837764099630121004) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 119854284357656) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718491165) (lf 1008916275210747976) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 7748515291257270468616) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 113260637323342) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 9298167905236374257692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012120989734) (lf 1135030259722092640) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3260709) (lf 9002776801278559600660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 990893079265771576) (lf 13221568645)) (node (lf 10994736881380318609451) (lf 900799095412162576) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 50033618231379) (lf 95665028497454) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 882803388063408178) (lf 16577880243) (lf 16577880243))) (node (node (lf 6346382602072256233604) (lf 1116982327450206224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 1116991671687872536) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 981884780365381686) (lf 8120868889) (lf 8120868889)) (node (lf 16846315739) (lf 5460866824533992112136) (lf 16846315739) (lf 16846315739))) (node (node (lf 810733704834072708) (lf 95668451049518) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 67623924949035) (lf 774704905331245084) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 1008923970718318668) (lf 778331) (lf 778331)) (node (lf 2105569) (lf 8707529812508821061644) (lf 2105569) (lf 2105569))) (node (node (lf 778273) (lf 117660831318102) (lf 778273) (lf 778273)) (node (lf 8486430125394151096454) (lf 819749695819005996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16644882632) (lf 1004410478170505224) (lf 16644882632) (lf 16644882632)) (node (lf 3424565) (lf 8117450179329202356244) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 1098986069003108412) (lf 13356032135)) (node (lf 33538124898317) (lf 8265105194513416765456) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089988771729391762) (lf 837768491838160948) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 990893079467360312) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 113262784528408) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 109956800512024) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 102262098264122) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852565098911132447113276) (lf 9002677715489687502856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429905047) (lf 981884785264377910) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 819740899725983772) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 8265123242996786741326) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 801717703512834060) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 1135043458626453624) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1116987273641558060) (lf 1663051) (lf 1663051)) (node (lf 62129722662989) (lf 828739303625916428) (lf 62129722662989) (lf 62129722662989)) (node (lf 3178821) (lf 801731997163995174) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 828755793951522858) (lf 1106053)) (node (lf 368645) (lf 702640712344371216) (lf 368645) (lf 368645)) (node (lf 59928551710733) (lf 1116987273641852972) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 1004410478975811604) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3473789) (lf 9003074065242245660740) (lf 5033517067)) (node (lf 11745452175) (lf 94563637493784) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 9298086853637220974644) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 1004418178778546244) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 900809546141335580) (lf 1319057) (lf 1319057)) (node (lf 135802102669491) (lf 1135020364117164056) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 963880277192114248) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 7748461248061741924360) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 13086916684) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 8265069172313467502620) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 138546787516500) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 9002920912068589207564) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3342681) (lf 1098976173398392882) (lf 872488965)) (node (lf 8486322024707295297670) (lf 9150368766067990708240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714383) (lf 900815588623450158) (lf 16040714383) (lf 16040714383)) (node (lf 202318730371180) (lf 1099000915765919782) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 42334217805837) (lf 810737552788455440) (lf 42334217805837) (lf 42334217805837)) (node (lf 63225878470707) (lf 95665028186136) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839167513) (lf 1135006070466281524) (lf 5839167513) (lf 5839167513)) (node (lf 141303956283577) (lf 1062960569982378058) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 927836092177694764) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 1117015860944044056) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726917660) (lf 9298276015816687157320) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105473) (lf 9002902895471056437256) (lf 2105473) (lf 2105473))) (node (node (lf 88521223348365) (lf 117660831105108) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 8264925065921484406828) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892519) (lf 1004379691844468744) (lf 1892519) (lf 1892519)) (node (lf 3424553) (lf 9002812830075578630164) (lf 3424553) (lf 3424553)))) (node (node (node (lf 882786900221427845) (lf 3162467) (lf 7748515317645549535288) (lf 882786900221427845)) (node (lf 102815948431499) (lf 8043681215233716191248) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026183699) (lf 9150593962542034059310) (lf 63228026183699) (lf 63228026183699)) (node (lf 9224480056519836713138) (lf 909824987639660594) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907278172292) (lf 107212852920344) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325524299827) (lf 963870381587218456) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120770585) (lf 8265105215404137693238) (lf 8120770585) (lf 8120770585)) (node (lf 16846119099) (lf 630578718649188360) (lf 16846119099) (lf 16846119099))) (node (node (lf 810733704834072708) (lf 1116988376039227438) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109995) (lf 783712102170083356) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 123152819290188) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 6789149493632830849036) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 1135024766928781398) (lf 188431) (lf 188431)) (node (lf 4899528773) (lf 900814488574951468) (lf 4899528773) (lf 4899528773)) (node (lf 7315742763) (lf 945830694914506760) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 7748542319452104507412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1677860873) (lf 3178869) (lf 1098989367538040892) (lf 1677860873)) (node (lf 7315365933) (lf 783712100156669976) (lf 7315365933) (lf 7315365933)) (node (lf 5704933445) (lf 900818887158333492) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028021) (lf 1098979471933562936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 119857706909720) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025301) (lf 109958679560216) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410684874907) (lf 1008908578629353530) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 747672308961034248) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3825410069) (lf 1116999922186387510) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 900805692481929244) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 9150593980134220103758) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 8117396131735627300876) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 810727101253746704) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 9150512896649229615148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68726792233005) (lf 1004410478438940684) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 9002812839971183280166) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 882798990016872490) (lf 1597573)) (node (lf 1315106070263595012) (lf 774698305845559312) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 59929625468941) (lf 810743595539005486) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 990873288258060308) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 3383707) (lf 9003074068540780544074) (lf 13624254603)) (node (lf 96218744414351) (lf 94565516541976) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 98963563380788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 1062972120760156228) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1008895937198424092) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 7516880920) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057749) (lf 1117002666804412488) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 882780298319200264) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025421) (lf 10939662412) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 1008892084881096732) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007269) (lf 9150593984532266614870) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 9003074034455920082956) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 8117450195821876772914) (lf 1409392645)) (node (lf 466953) (lf 7600869285471334072336) (lf 466953) (lf 466953)) (node (lf 15101190289) (lf 1008901980485681198) (lf 15101190289) (lf 15101190289)) (node (lf 7852679251) (lf 909820589593149482) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017453136196747268) (lf 927831143100301328) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617462112403) (lf 900818886352863256) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120885321) (lf 900819986669961270) (lf 8120885321) (lf 8120885321)) (node (lf 2056315) (lf 1062972121699680338) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297269) (lf 1135043453861691416) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218653) (lf 1008919572671742028) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 9002956938666584981512) (lf 8658034801) (lf 8658034801))) (node (node (lf 720662262378037388) (lf 7516880963) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821732469624815622) (lf 810742496027377708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1004393985495842824) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 8117396136133673811988) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9002956965054864048184) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 1008885487811264528) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 819754093328646196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 122607895019576) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973575) (lf 98966985670680) (lf 1140973575) (lf 1140973575)) (node (lf 4094107701) (lf 102259682131992) (lf 4094107701) (lf 4094107701)) (node (lf 12691900401952093700120) (lf 9298167919530025418806) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 70926889492541) (lf 6124985639985762959368) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838675991) (lf 98966985932852) (lf 5838675991) (lf 5838675991)) (node (lf 137451504287914) (lf 7379508363183486566428) (lf 137451504287914) (lf 137451504287914)) (node (lf 12987084341976450695200) (lf 1135043453861691468) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 8707610877302113878028) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 1117012567442522202) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512069) (lf 900814490990870572) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 1062924286098661384) (lf 15906726091) (lf 15906726091)) (node (lf 3440955) (lf 8707809040083765051412) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 7453376426261984362564) (lf 79791760533807327459983364)) (node (lf 15906218155) (lf 85767544340504) (lf 15906218155) (lf 15906218155)) (node (lf 64327135158341) (lf 9150485879449511854132) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 111057050353724) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224988445433233416) (lf 10939662360) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134152566751380) (lf 5637767192) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191345281055680184474) (lf 927851479636213832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 765686707470549000) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 963872585778118714) (lf 1269787) (lf 1269787)) (node (lf 11658900734476825231388) (lf 8043681221830785957916) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1990887) (lf 981902372551442516) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 990868890009960460) (lf 3490065) (lf 3490065))) (node (node (lf 6509830169) (lf 927820693310210064) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 94565516869676) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824868412175078228012) (lf 1004413776973873164) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227975) (lf 882796790993616934) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 8707854088174666743850) (lf 1597575)) (node (lf 3691307015) (lf 774698308261478416) (lf 3691307015) (lf 3691307015)) (node (lf 1695823) (lf 810743597954924590) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 122606687060006) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 1433773) (lf 819750793317302296) (lf 1433773) (lf 1433773)) (node (lf 1108007568553951430) (lf 963869283820683316) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 945864779774967878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 117655261069336) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057693) (lf 963880278936961096) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 990866690986704904) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 113262784577614) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115941660810297348) (lf 8265105201110486532124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1008926170815397978) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 9002758786880050085908) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 9002920932959310135346) (lf 4630683653)) (node (lf 32438613270539) (lf 9150395787665754980368) (lf 32438613270539) (lf 32438613270539)) (node (lf 13826064528) (lf 9150512897748741242926) (lf 13826064528) (lf 13826064528)) (node (lf 16846332147) (lf 1098971775352168490) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049483) (lf 963877532305375248) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929061901273753084066) (lf 963869282075574296) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120967253) (lf 1008906378532192310) (lf 8120967253) (lf 8120967253)) (node (lf 16980599027) (lf 1098999263142862940) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840616371454885892) (lf 810743601377476654) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 7600833263271384809500) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 123151745450060) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 666609714691473420) (lf 17249050849) (lf 17249050849))) (node (node (lf 990878240020267148) (lf 981902379597906006) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118210990497927) (lf 8264952087519248678956) (lf 118210990497927) (lf 118210990497927)) (node (lf 136354878750920) (lf 828737104602660872) (lf 136354878750920) (lf 136354878750920)) (node (lf 3506479) (lf 1062930883168141332) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 909834881834975292) (lf 11208351879)) (node (lf 1417261) (lf 1008885487811330064) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 819754095744565300) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582258228) (lf 1004411580903374904) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5301985295) (lf 107214866432024) (lf 5301985295) (lf 5301985295)) (node (lf 4094074901) (lf 1116994970222805016) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357961242) (lf 1008908577555447866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 666607515668217864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 1135006073083625524) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504365) (lf 810733702350274588) (lf 33539064504365) (lf 33539064504365)) (node (lf 843877) (lf 113257214541902) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 1135030262339436640) (lf 1826977) (lf 1826977)) (node (lf 1646789) (lf 94563637755948) (lf 1646789) (lf 1646789)) (node (lf 16846250187) (lf 666609717040283660) (lf 16846250187) (lf 16846250187)) (node (lf 3309885) (lf 6567806593440074252326) (lf 3309885) (lf 3309885)))) (node (node (node (lf 900799099506311300) (lf 3449251) (lf 8117477227315245695044) (lf 900799099506311300)) (node (lf 1433647) (lf 1116978477548142616) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 1008905279020564532) (lf 7852499029) (lf 7852499029)) (node (lf 1135043461982748852) (lf 129749620613180) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731956877) (lf 136352529055768) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258023) (lf 7516815384) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1008916274136842312) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 801715504489578504) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107389979) (lf 1135009371618508858) (lf 6107389979) (lf 6107389979)) (node (lf 1515681) (lf 963856087936237596) (lf 1515681) (lf 1515681)) (node (lf 1925315) (lf 1135024762163740756) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 7453367388276404027404) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 1008885487810838544) (lf 15100813469) (lf 15100813469)) (node (lf 1053955576127045770) (lf 963864885774172204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554371817700) (lf 1062926485121916940) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162443) (lf 8707745999584586399782) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p31590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1a1e2c38f07890ffe1c883fe88030e442004469872611a224fc551093d12862a884a08abb15342ae44fd8a9e13f227cc54f09f113de2a784f689f7153c27d50ad872242b21e5c38f079546761c9919ca30f08248c350e58aa243920e0c20b0381430e02590c28beb081c2fa50bf809a42fa8edc5970ced476609a8c98a3af21143c2c87f0f0947562d7822c845716e411547998f32075a7cecf9d1f3e121480051d3807e0e7a3d7c87f0f5d1f2e43f87caa3a306140db51cf8cc247361cf91cb8fde21ca8e4c11522f5471e147809904b11eb68a287aca38b1dfc43951c380be03ac89d51c1831e05421e5c0670b720f2a8dfc20b0d8a1afc16240eb81d6039c015439f870a0e7a8dec471090e120c7e251bb8d8614d437e44678726119a7cec48709063e728dcc5950b8921360f9884d034a1e563f28794a36f1b141ab51b5815244cc0d143a9808e0ea28d9c4c7097e12b458e487d90fe21f28d8c5af0b813e3e20384151f1d46be7e58473211145ee1c2803f027a45ec1cf44678c9a119a8d6c183017e06da233c12d08cd46ae58c806f14c546a68d48ba50a2a2e128d4c5190a4635428d3c3910bc6161a042c04904ea02123dac7e30f693b5e7778ed703363b228d2c12308d1468e02281492343006c03d519f80b608b28cec54f0aa2118a8cdc5b70b661cb28ccc3930246119a8cbc6c506b146563a08382a3270e4c2334763907e1d8a8c8c0450101463e10385af0451434e06c837b0c261cec895862d0f6f434c3db518d81b20a2a8c5c6c506b546260c281bca30f178c050825aa30b1cc432a86e2a307187c30d858689af124c26b439b870a0e6a7c6c08904953e2e2678d1c9f0712ec25a84b91a513dfe7bf8f8b1f06101c7ca4f8b9efe3e2c2028f849f17102c7bfcf8d1f1610447bf517f9dea05b47d050c987121744864917ea1171034204908aa30300ec8be517f811e092a8bec58b07411fbe41f87ee8eff20fc3bf517b8fe21e063f18780a2f315d42bb86d08ebb16e43ae5177827206928bac5950b5e44f28b9c747040a0e0a8b8c7410dfd45be309837d01b20a228b6c62b11162234431516b8c2617ac31551698a8a1cec2ab4703818602fc381805f0055459e2c48033222545962c486db0bed458e2c685cf011244341249161a19e1e8a8afd13d0e7a1cb28aec6ab0d661cb28adc16d090e04f28acc29d013603bc1ff5157811e09223e1c8850f8545568aa85eb0bda354a8aacbe30bd230328a9c5910b1a423a8a8c12d08d50c1e1bd8306a29f12a425a8af6a29b00d41ce422b840e019c14a822aa29712a425a8b1aa293025c1fe51478aa21824015818103d5451644b87b6a287210c8a0c88d0f194476342911ca27f434c407513d8d821afc2c340d18bb6188a066c0cd0022034289dc207045544e604b83fe8ebb081c3ae51378bbe0ffc1fd80230d8e161a89ac5970d621702899c1cb01f144c636185350dfd44be0bd84e0a25b184c316512b8c26086c1455129812e1002893c5350e01449639e872d0d7e177c2c351238b2a44862eb86029093212c424511f8e8a1afc33386faa23b0dec10d86130516073c184511b8092435c01551198d7a05fc1a451178a9e1b3c39643a7809a0e9a0e0c64d025a0b020dfc1bf03b2070288ac5a500aa0eda889c2e104de085a888c8590f49443e3a587e6891b1b642468662a21b00e41388216a21717342f9510180864402884c2e104c2085a883c10d00f54416082807aa207031c0d481af03d5440608280caa1ff0e742fb90fd8fd6216643b8858a1f70b8487cc6db0cc543ce086843e8f6343cc3d850eb808643aa87bc69d02ce0c7287ac10d00fd1ffe3ff90f3910a1f9a878c019002201fa877c7ff110a1e8a876c019002243ae082807ca1d311ec08b813ea1cf16441728216a1cb1a740b384a2a1c71ffc4428766a1c31a9c356872ca1bb012c1d341518d8613e20a5c1510026052a042c095018d020e042800f010517e61c890dc8beb16bc1888063045915862fc85610be9437e86b8146a1bb178c05083fea1b71b341ab50d9812a0a3412c50d7823e04740f550a38aa618842184703835206bc05f81eb023a428a380c7010e321c0a851c207019200ac0d481af214542c610582ed21611fee41f87faa1ab1c5c316889521a7225c43047f3910a1ffa3a5c74b0fe54346090814ca19f22143d843ab8b3a0eaa40fc5cf04911d4e3a9881ea19b048c0a447f5804205223a7c74f0fe90e961c683a4a1970f642e150c987e21d5c3d950c78bee1ffc4428856a18b1ccc31650c38b3243061c683df074d42fe1c6859f0755201e090814e8eaf1d5c40350bd83ee15140378557217703f485cc8470eeb21a43ba460982c2059401546058c1215b430250b782c6057c015475d80ce08b20e9c1d303961aec1a586e50fa6225c444475b8c261cec2a380d903f2155c42088470eba1d6c418877510ce138407c840f0c5542d604c828f04b919fe1748121058119e633f856f0cf142ce26084bf09522c82858c1210c860b02857c1db03c206f2856c183030e1002855c41520bd42a60ee81e30379416e170905aa14f42a485590a69ecf3d9c1698f7aa1570b6c164902ea1530b5c85450a7a14e42a617082cb2049429e81082d32095429638f805f2147018c0f550a180960eaa84fc049029d3f56237847d1fa9) (ReplayFast.packedGroup 6 0x1ddc435877122821dd44ae825f043a2b1c89686290e16179c0988c6b231605dc8ec81a282630df40bc824303461e6c08981310e921e8c10b5251995a28fc5b08c83015607c439985e9249a308414f8c83195a17a43698a3f16c202ac5e180cd0c0a493e1b88f78a49b03643099174a49747dc07c5249947e2d846418ca9195a02ac28e873b217a2b1a88ec3692239491e28f87350aad4916423924390ce44b2920c23b22dd48fe27f9170a47b08f41a543af887210dc63b83af191948ee03880faa473326464148938d8a10841f383e9194614c444952378f0a1dca91ac7ab0fe148ce8a2876ea4631af41f484e0a45f42dc18f522d81be108a915c77901f148a628f9142a44f1b3c27e514383e602a48ee9143108e072c3ba80f8a44b150c27d511d8d7605e41bc851f0e6a07cc2a2884110861f4c8a0885f06960d240d281a70dca1b8c88e80890b9e18e408a80ab0be6215c86787c30f3e092415886890c2a1e82908c6112421488e02480c89127064427d4799a2821e623cac795112547b60d391ed01f148862d7921f80b644ea8f3d1e70aad48762d7913aa43716741d15219830e13ea90bc6110841485635c84e0a4071f8c44851118b1a09c488691110bed450e0f99142905f1e0441748898d76226c309823d10c245143e992030511074e35d86e503a622248a282888e13064436784fa8c5f04d40d246298c5e1c243144c998a2a32628a1d1dd2286069a909c8490f7d484606d8420a41f165c2e2520d82f2069a905c097019d48260d391430aad481e36184fa875f18441d784228f2307c42988c83194602ac0bd81a70f221dd48f18c7700e603f28f1c43323c603e2902c5231931480e0e5834a80ff470c03f520181fa02ac64151ff8c2218b28fec55723f7212443551f98ef203ea8fbc80f0edd47d60868082a3e7185c145519f8b5e467a8f8c0fb23df1de431651ed8eea1e428f5c7530fd947a635c84dea3cf1b9442f8842a3cb477485c80faa3c7036c64651e19092155a8eac1871945473e03780a901f942ee0fc80ad2176155a8e1c05700b207aa8dac7550f3946be2ca85c0a26744cc0d3518d895232628c0d0bb23b945f60eb884ea2eb03e431587798ef221b28b5c043018e458e00c807aa2b7163c8e751598b2a46c28abc3bb0949453635c8868a26f036c07d512f825a19341615125801e006c0a7511d8dc61624372470380921c0a884c3912249440e0f891b4a1ff012488150fb870a43fa3adc5030eb5439e10391d4a1b30e448ac50c986564472845c2072385227e8de91ae913b00c48ad489b8e6645aa246c589091922662c890fa912f103c8454895882a4602446c08f2191222e1be918c910f081c8ba4885870a45f243fc27122c521de1c2914c90e317448ab48698a8e44ba425c03d21cd20fe2c89108906b0e4489b47e584124362144c37d05110fd61c483f48aaf15142ab43b1870e0ec21dbc387076d0c261bd830885170df4145428586fa0a121f8c38907e10c161bd830486070dec181428786fa0a1a1cec38507390e861c283a088ab0e2c22a43b3870e0eca1dac38707690ee61c383b888a30e2c228445987161162229c38b08a513862a384e08843152c21044dd8a8e13723cbc7e50f2d1f463f287d08f831f943e047798fca1de20ebc84b03ad1e4e4258792901b212c40648179096205a3f1c84b10691dde42587768f13212c3c4400d8fc600323f0c7e30fc11eae3f187aa8edb1f8c3b647658fc61d923e2c7e30f891d5641f8754905b20fc416476b907e1daa410c83f1041219e4348866902b21a440a47bd90d21ef208dc87f02351f1e43f87c6904b21fc412485f911a222a419c88d1065202e446880a8fab22343ea47a1912e1e823acc8970eb120c644b8830901f225c40747d3912e1f4a3e4c8970f91215642f88709077217c41d482b90be20aa3eec85f0fb920e643b8838900721dc401476990ee1da2414c88710511e7e442879e8e9322143a4481b910a206a38bc89b0e2d214e44f871690a3226438b484f913a1c5a3d0c8950e2d169e42a85a68ad321442b4479f909e15a23cec8530ad1075e3cf81d68f371e740eb47978f42075a3bdc79b03ad1d663cb81d682371dec08d400d8eb200323aac75500191d463a8800c8e9b1d3400647498e9200323c6c1f30a8a155c421888d0f1a05e40d2888b0d761b8c42088970fa60b541a451138b12444a8efc04d21810d261bc834886970de41a544df8a8e137a24bc549092d108e2a5842287df0e241f743f387120fca1f6c38907d9115e1c584569fab12147ea51c78412471a1d5c38d075547062a791c087530e341d441518a9e05428cfc207233d42861c690a0a34f08248d351a5872646928eec1f922d145261c89148a2a319348a85129872244a2886c58d221944661bc9118a2730e4489c5115870e44521d3c38d074d43761c690dc8863154c21842558412095212cc20904b1095e104825689eb153c27a43a3871a0e8a201c39108050ff61c883fc87f70e441fd467f841619fa231c39308c508b6103822c8453081c114422f840e08ba12dc20904b542d610490b4857b082c15e42c184160b02235c39308d511961c98464844f081c11343c9871e0f22253c551094d12962a884a48947154425142c584160b1215fc20b057d0b0e10582c284bb082412e43c7871e)) (q (ReplayFast.packedGroup 6 0x9c4425535985a60b9476d53578b5a0f1a9aad2e108a14d4e170826d042d13d636184f4a6a317643015281851a4a029a7c5d707fd4d3657b84cd1a7d4d2e2f18400a6930a3489d53478ace0fd29a2c539030e150a9a1c18709f90fc604585cd07e13e362e7826b1f194d06185822ca67f1b1437d533d886e0f1a99dd2e108a50fc620783f0a67317a468a5337879e4cd620a839ca6671c8438d93318ce61bea94bc69d252d4cbe2b6856b084a0f1c00c83fea65b010410b50c78116173420790c707e14cae01c80331da1172617685c8a65347ac1d053278c824c9627191a4a64700840655321843e08848da531f8216033298ec1190c76115a98dc6f70b3619f298cc00b05651f6e3e187da8fbf1fec3ef5317884a025c27183fca62b15b42be8674a62709ec065477d8e921df2988c3d90b7d4bf623992fca61f173c2f9530d8032032a985c5770ade171296ec04325b94c260098021019143e623d863721f14c1e2f49174a60b017403e530380260084980c10b01914bfe3e58772a5fb05bc09e52fb8c82464a97cc6410b0d4bde2be825c8ef71f2c3bd52f58aea17fa979c59b0cea15f42ff52f182420b12977d2b70f6e222a976c5d722714bae2cd86f70ce9472624791c88cef15f433b52e9801e006c0a652e7811202ca972c5e301420972971c57507fd4b863a987f8845f16e4033822ea5bf175c89452dd80fa4b6e00c80c8a5b3017487a52d789c644a296ac08f0ba20fca1f0c08b016d0ea62cf83e1075142862cf90a0a5a71e9c42a865ca5a30f7c1d152cf8c8219d2966c59907454b2e096864d05894b262eb85fea58f21642f852c1a58202ca429c613050e1f04429479b8f7a1e6a962c089016d4b0e1a085cf1f194b063b487a4a57f06d484f43c98b5a0f2222ac63b0232115295ec2170cc221543d352bb8b32477a95cc64123494ade309862a88bf117c25352018c964802372c6bb0dc94ad62ec85fea493037c92440e181c2038c01552b38e864ab2958c1790d760d22957c7350a0a155a956c1ff0ab91a2e345815d06114aae3e587d6a553164c1cf52a7899a12d46ce52a5a16e00ac15b831ca5471844315511b812a082488d52a18d0a0cb4352529f9e2605b47dc5293a5264554604529d865a055494dc68506114a4e8aa8da70bde353a7c5c4bb098e35e27c1cf83165e2bb425b8b1c9f073e0c7c58d96a51b4a3458c84bd15e1425694984cb21294a662f586e8a52f059c25352958a0a2a02949d2931a4213345745293896612d45785095899212c4590507f830206da095cf7f112e41fc20a9094824f04ac09381eaa3af475c0ba5291837a46240c1825aa51f132c2608d16a51b132425f8ae6808f0f84023528b87ca171a944c51b0a3a14545ce5287830a07aa942c18506b5472e8e5865aa5070254940c5d904b149fe0c291968b93190c33d45c78b8e15ac2e4527d8e66145c92b513383e21ddc3c99132a4f71cec28c9256a48f491c93cd0b901f149de3bd878502e907260e4834aa4eb07cc92352738d721b9292dd25b034949c6022807ca4df0aac88c526d82420af2935c1670949074e11e81d2a3cf1cd48f3526987260e4427b5267830a06ea932c73303e217ac40cc0a922e91e5e3cb8818a4c748dc0ba517d82ba1a2c8be525d8f2a069a92dc7930fb1492e3ca86e28f1b147c3c64cb1816632b63b687f09953012c1d54ca38d9a09441ad4ca1808a470c0154c99a38601ea023c047074932360c385330379320e925842098d7165c33d4c6190ce18a2610c1f5178701bc07d4a3f81b603e2449d235073d0ebe2f4924c826304c44498c83086e3234101854d195a0a8c08082a518422f0c1be80df0bda18a44358861102e45141d792512256478c6508ca318c208f40b38c6b032207aa449cca9147e224a63bc61322562d863db862a9127320c656889319512b1e0c081830055224e39d813104022b1c5b0810b05460a946108bc30c2617b4315886b1092155c27f850311252b1e39d851d0aae211c43382a3054a30845e186130bda18aa51fc1f7158d25760c381bc826328fc92d8c9912ba1cbc09881ff195a1ccc65885370ab925766418cad193228fc92e8bc3015a17b44ae80db191a10cc63b926180e618a43bc80fc92bb28fc6568c8324ba2f0c05685ed12b9497692e829f18410c560f583150539497e3ba879a902320cc408525d995a184c51f80d9190604c464c81ff0e8e48e463b8433191a157430985330a6e328c65892510bd2203c430862aa4b707d4563523980e647c28c6c1852315326665492390882110c15380ef0c42320c5e18cad193217b451f80ad23ba210c405841b07ce10c41dd918d194148e614f92388eb705fc35e875aa4b31c6c39086fe90bb1db442e5239984232a4656873b147e491491c91dca4af49148ee525582460532929c6950e5949461f492498c2e1082902c6c906b24806323872ca3c7185c14451d983fa46228eac03b016d3dde366835a912747540de421d8d8614c437f413196c2320c9028cad24a232c40989249147e2d8464180ab03e20a7c5e180cd0bda08746358f7718ee10cc8f18c8d0ede184406d880f11253dde0f880730c521de4900495d81f21e463bb85e790d618a210ec3650f223dda098cc21195a28fc5b08c8324a232c415381f10156036407c876f228a45bc11d86131116) (ReplayFast.packedGroup 6 0x51ec5ec8a99098a2fe2a3dd47b099e131c5e8547b9512130c5475479a8e24a5aa3bc049029151d6251849f02ca0f1aa39c393071e127aa38c20b072619342c34c01a8d6510454748d391a2234c2c342b985720c7225bcc01096e12ac5fc4c0197e2130c600546f89962fd2a36c609094951ae26384bf152903c607881eaa8af1294a2b849ea8d3026412c4d2f9a5e346432b8c78a8cf355c32b8c84a8cb33fc2678d50a8c748c44089250a8c313f40f084a6969b04dc09a8b4c8f2b194c32a8abc834b1b8c3ca81a4a8bf196409854438e62194ca21545d872e1072a2dc5352431516615a90f696bf059c1904b39a8b22ce45af5459826604d464b4b39826e2e6205cd45901722ce2a2cc133026a2eea426c84d0aad2d565aa813518b134b6a2c8d2d098a3632a2cc4cf098e3452a2bc16108d1515615a9196a41b02bc28e920ca8a70fa420d545183c20c829f2c15527c948360f983652419513e42f887aa89b1f2c184544b896a35eaa24c0410741511e86b8168a88b1cac3938321069a07aaa21c5210dd1510626084cd17f15036a0687a2a87f16941dc543d880e2212a1dc191031211a2a1cc167063d4b1e00d807ca1734b1c3d240f5a17203d2a0dd41b283150de0938468a4bb05ec92e9272a86b50cc79683cf1e5150ce1ea83d320f150c61ea9064a85f04cc0ba5359a6b23b9c1688f04a6631c8c38e9330a85b0b94247938c8f1b1cd43c6542b80020e726cdcda5166612d46cd542980c608b2a13c4b709862c42a12cd410bd63512a10d421166636342608da4a847019c89d5421a8422cb425f8b16a84313342638d86a74719549d1528da51e4a329c2c00f2709507e54a941d89662a42a0dc4cd09762ff2a0cca99181612d46005417880e21daa0acbc50bd22edaa09c12105815046a028880a81f2eec5fd865517f102e609b8b40816b02e400180b4a81b045c3a4540b85d206daa04c3dd00ba4d5aa03c3e50105501643386249eeb3dd42038f72a80710247bc5401812a032a3bec77d027d304e32c865718254ffe847909708123e5a9fec1fb036d44e62139138a7f701741e342b38c72045415953f9827e002c05b53c3822a4f0a9fbc01904b14fd604e8258a7e715bc2b5830b26824fc600d82c48e07081c38151cf83e2473a87dc58b21f54e9604493a4a66f00ec99b50f985c643e2977c61325dd4a66399929891130d9c444478d86c61e329f6c48327d94f862d493e09b2f46cc6cb53d383f24f4a9c6c59327194e3e01d938ea38b00ec8e252c384d24b0a947c4cd251d494606f9250a46305fc918522986e248a2895c37d22554cae2c993f0903f09ac40f52b180824caa22fc69508bd4a0e1b492b0991b07fc6464895870a22523f2c2750fc909e613c9282a7e301041ce4a7988f629e240fc089103d4fbe1ea8485073d4fb62c783d5073d4fae2718400a7d301140a6526b8d3a49aa9f3c5a90b561cb29a4c5af26914f963428306a7c700840098109036603229f0c5d30b2a161a9efc5b1078d4f76393855102ca12949edc06103d54f669eb8d2b1b16131459853d7a7ae34642608af2a7af12f42658b1aa1670cdc114507ba0f60b4c81848eda4020b0a475c8eb11da161a835c9c9096a276a82fd05f0822101c835505fa0c6102c82f4d97a1662cbc85984af1b2d0b9e15582e6a7ab18642c353d381b249e48ee53d18bd61ccc315442381b6184421153cf840a1d1c2ae53cd813e13ac200538d80824e329e5c50323b94f260378a18a78f07f41c153c58c224dda9dec473090e12149de8e9a94f300f41728a78a78718e415853c1892611529dfc4af1a394ef68ce8e8ea7770b7c16c8e56a77300041cf43aba1420eaa9dbc28d06b54ed60b68ae69c4715442a98e22a7671dfc97ec11725f94d7e3e1879f0566172c9af53b180b6010c88253af86160b0400d9340a75b12d464853ab85de36de0da814a879715442a98dcb079636da9d4c2e921a14dbe9d4936f15854ea625984cd157d4e9e2a9854d0216110232dc5e90cb546060fc9180a74b099c0d080b6a747195c6c74cad874232b405b53a18926397a9cfc1950a754e760868045234205329c3c195270d4e561709394a637190c176931aa73732b41ce444f8e92113c3cf47978f2e1082711ce2307963a1a9ccd36d1d1d0206022805b01014e5e09082c2a72b0b4c72253938bb2180298ec039042d136e26d931ca6d7190c09082ed05854cb62c9932c83bf42842a681df03ca153c85f936aa1d301542d283b494f318dc53c90e88757012c1d593928ea31d4c3a84f8b899a3e2a9c9c7250e3e15342a786fb0a714e0e37b9382a72316748ef538f88120e829c6c3a1246a4cb29c5c57d08d5100e2a785530142178c20153898c860b0a9c3c6d30a794e1600c80c6a70715342a78538a703153c2a983fd07f600442b690c0a6ff15442a79150a38b104c1d04a79a38a198a283ca790a0e2c9428f8b2a8a0f141c2898b30a6fb1c7c0ef8382a3c7037c8f1537b8aa22c429bcc1f310534dd42ab47e989a620a43f453778e7647749bad1fb0c594dce02d9371808a441a9b7c4bb19394db62a8854f26d14676320919ca6d706dc29d5369824611928a8c39322a14d9e2a7855326cb175c1fd53638e7e14dc95653618d9e06441ad52958abe0e7a53cca79252a29ea9afc33f04b54d762d79340a6b7))) (q (q (ReplayFast.packedGroup 6 0x28ce55b806f1465555603a807313dd554e202938caaa31a6425245c58ada1712697d201057d345e697945f18de195468b52bd8b224af2a2fc65328bd553e32486450e5955366a28c7d0caa350aaa5c1ef03e227d2a27d44f23095526571806f148d18fe31f863d0e59551e0f883710152069aaa2d1290d9a178c1ad55438d72142c370481983e220628f9c0df23e5550610d888aaa7f1a3c3468586a98317eca60553d8e8a0cec9e3553b8b7616f489e46f98e7a1be2a9cc73701b254de89687b7225554d61ed9304aa67008c20055318d221292230c46109f954be30980d9247154ae2ba857d2a5554b62b5856f28ea515ca95c46900360f1aa54c3c5295254a62da872caa43037ca905527a7ce16faa92c2070539548e8c3829caa43184c31587b70515547e39b862caa2308f4a8841418c2e49240a0828aaa3b1fbc995551b8c82118aa44c57b291154662b585750c0149760f8837101524972a8bc04d074954562ef83faaa2717543005511a3c649240a0c8170f7d04ee0a0800502750f762d683dd0b85543e2ca85750baa45742e054ef84ee4d429bcc73b26f113861f486110e6617a428786b90c4a21ac3f1881709c252760e58420a8b7045c08a9034a8734d149fe8542a847109c2fc53ef891e224a018c03127dd29e62c88a78a66f162c99b50f98b1243e29f2c1b529dd0ae634b82b8865b0cb49f2522d8c2e48b29f6c03527d9507e361945aa8371a74a1c54198b72508a89cc5db2271117e0b0845e889f0e2c22747978a961e5a429c37d10a531de1be8c76a7bf10ac9ef506ba832506ca0f4d7d9b2e3e2c6be8d889383270483588fc9383527447984bb1381527626684b311d53e2e7c5949ca9b3512ca6c54ada95a09f2a37ca8f28de2f42a86ca8f17ea12d45f8550b89521304548550984e209947af5507938e274c22389b8a89709bca2554998bb60feaa25c27104ca3d728ded49921c9080e101843a8b5316a43114fd9877649aa44fc89f237a12142378fd89ecb512c6c3483990721faa7b0d50704da09847b084771ec9541e130826d1ebd3b5e03a8ed6aa0b131c57e45b38b6608a2a25d44b162e2c7e2548b1ea8971304a25550382aa055c6675501856a46daa3ed47d097213145f854ff84da3d8a7f9cff3046e08c47784ff39e2608cc7f954fd9ee2098c80a534f8b6210ac3114ee1890e3b827a5c26d04c23d2a8fec73b23fa189a765c2611d9547068e0934ea9f708048ca4ff5846e08cc7fa4893a65a164c0208892a2f7045c23c917aa46b4cb491a932aa9f30be4a6982f2a9ef0be418582f6a9eb16cc89d54f38b660a5489d54f1806a456aa77c049219953b63f387f307e553ae31b8662a9d316a4a73c5950b85537e0a482f6a7bb34742578aec90531cec414528d878a4f7c94694df09ce4f7214cc2992941539638e872729653cde23784831e6d538ea70908f08e2421aa70c46f0906426aa6fd3df251a006c23454bd8c9a52f2808c03d1dc1340e1329010964333e457184c71a052bc65908af0a9bb177431146ff8e461c7437f53758e764dd2a6dcd5115fa131c69f54d99ef2098c80c54d796fa130453a5427824e1192067c0150046033a690c23d23c52bc657894271a2e12bc690528d8e4e16c4a3a94a89a534a346948aed162a130c59754d59016218a8fdd1fb0c51534e0908148a9a30c24a648286a99f05b47d84d7d9afa12d458c54b38cde1ad28d9cf8b23665276a4e8b14831b46dc0c691968f8f0b1417b42e78f8e0b9a904c51b0aad3dfe2ed842707f51cae39585dd04ba52cc04c81ea912f07e4904412b9efe04ac44b841708264202904c0ab0a3a4822317c5250c5d53362f486e4a9970eec25354c98f7a1f32a63c043019133ce1b78cf2a98b174c2ff54c39f620b4481054c18bfa161aa5fc85f0dc103d607a8556a8f318641dd9478a97b04b423454bb8a621be2947c2b5251e0d62a1fc055287d52e6021807c9a534a3469484cf098e344aa48c0150046032296dc00f25b52d56a488b54a96f076c18f54b5828606daa30c7230e4e5182a05c18528160d62a59c09d295952c60aa83029b37366ca5994b1165952ce26684bb1b2952c62598b1ea95f10247e4488d86822232071c0e300d1509e26384bb1a1d2bc65738ae9095a2bc2590cb210972133c2628d7c9643509c58c84ab164152b62ee825ca95316c41e2420384061572a32c56b29514256a328afc9f0742547c1546da8e651b2a55c595290152a62b68622a94f176c1ff54a5812602440f554a380c20f1aa50c5dd04b1527e04e81eaa93b12cc588549b94f604e4561528f83c20c72694d28f1b121314694549982ce51c4190549780220962a4ac0490fea033aa49c5dd04ad5246099813716cd523e2f585ed190924ae26084bd151124a649589290b0d523610d868aa91716a42e15489803a0f1aa35c121257d48c622d864e906715dc2be86228fb7152c91886bd10650dd63ed8374a8830c7418d816322754fd61ab93f506b106360c68258834b14940d24c0198022a64a208c0a980351ac6008bf4a8231cdc32a85e928221a928bbc17906c245daa43c20704160c6a428c7230e3a1bea419c83310a152162d485c0a907149492dd28306d205e492d54818b5216faa3fc5d30c054f5630e93d4a8fb2a3c2558a90a80741b4a0190649faf3f5c2378fc8a8f7) (ReplayFast.packedGroup 6 0x2b34342874105462a9c309821b0656534414381d10f764514429887d10c21adc35286270ca2179437d4b6196c250461528a8ea3f707248fd8a7696c32c5c2f58733159a0a8c553821b0c262d84143537b8e8a55ba8fdc52715ed46ee11482270aea4fda0e4c1c9163254f48dd486d81be31da3e8c745278d1a2e3e8886c84f347ec8ee41c98d162a3c58b8279163617ac0e482a313f218a4435884915ee4dec58a851b23b94dee13c8b1b162e1a849e785331626138458292ab8866171a8ddc68b151e1cbe1068abc8d170a7c0e4caf7154e09e458d81fd03922a3c15289f9162e036439986130bd231dc95b92ef159a218c10c885f06962c64345832307020cd455e879528221c3437084ff0a36157458a468ba2e6506c7c5434b8e8a56920e4c279163617bc55381fd039245cc1c18b150e5e1d1428d8b19162e184c8fe81c51f1631dc7498acc839309e458d85ef04be2a9c0fe8323041a2af419a953d159a2c6410d86850e62072456c834b0d161f343de912b162d1a2e345937b2b810d2e342821b039e0c243e68867256e2c5a0e4c3670d7608f40e481cb039e0d2c955830884f309e455e91bb13f24f2e15293caa37707f43a080f307de2c4c8ca8b17293e2a9c8dd8613159a0ce4a1b8b19160a1cdc57b862d227e4942a4fc279157a0a7c9e5c20d151d478639d91e087df061ca0f8535226206ec1f781bca37707f458b80f30e822a9c153821b01b2184c1458af70f7e21248dd8b13030e14d4898827b037946ee58b93cb237550de9b18b1503fa465419c8b1909662c4434e816722ae34a2142c0ef2a9e50da13cc1fd232a0c8c3a083352a7a2b3458c868504f20a7c1518a8f13f22c5c14291bba6c62c52142c73715ee17b4314886510d621f442486a5279619448dd8b1284f354f458c81fd232a0cd45668aa704f20a944fc9539162d09e61428aa70e8207f48ca827915b22a3c11e8335159a086ca9e8b190d0a0c8c58b87370c265344143815302ba451458888610aa2189ca05944a850b2a9c3a081fd232a09e456c8a8f047a0cd4566821b2a7a2c643428323014a042c4fc80d9050a1eec3df87cb0eee0c240e180f8a817095404c949e84f31b148c6927f28160bac13c86faab83061418283090552054c1ac8355250e1b348e341c986ce08f435d82850f761ee43e587d503920c22adfc51d15ed48ce10d80d90c26222c91980faa4c70cbc03781f50266498c8e755bd89ca118aaa6c5750afa0b0ca205467aa9a517ca3348e591ca238c01555bb8bae1002a23d44703d556e61308f62ab63565c1794f9388de120c7c955258b2a50242ff55098bda17bc6c754098aea15b42e04fd78af615cc2e04ec18b0215cc2ff4ebd8afe15c42ff4ead8aea1712751c2092a493a4e9359419283539f6349831c9cd32b1c0db4e3baa1240741318f849763086c5d84e2b884a50226fecfd7090a11cc8434dd58b9e17da21ecb7d1a8a147c69f4403a74e100c6ea83e508063754086854d0aa610f2201cdfd1cd23b047158ead08064e047494403880638ec0448591007256c47518e7d196210549b38ebc996332c443b4e7d8aa6153407984409c5739a476085911bfa56c41198e2b0b5e56dc7498ea3081221dc3f887ab265a0b8473e55b78b320f7c2e14e69846608dc7158e692b6b16bc89a55b3821a0a9a751c3cd0aa2154c1e883c51d4556c673e826d274e37f2ad7c5950c0111ee08b845788f618dc22b55ad8b3a4b223ebc1fd03750b9e155928302720b9c3eb55ab830e07fc29981baab231a4424f556f86760e0a30fc61f0e5935c60fd80c303790f162d683c4934b14c40a849a38a9615146ae8b8f134a268c2a38d670ca21c440e681c70e1604d4ab786b12b5619042c395911ae219bc645814b065e3812ad5c5490a8a152c6b290e519860ca472c846f1cc55646925837106d22fac671825126c155be2a585451aba131c6b7418f831e5642704c0432add122e73d8e7309163822ad4d5892af613eaad3c59b0bfd569619c93c6ab470c8c8b955a1866a45caacfc1912b3b1b3c1ac44799d6a11e474a559b8d22455aaccc0831b89565e2b985850ce9492e292924b0c5d56562cf83a2ab27165c33a557b8722166cabd53399a324ce467c5591831600aaabec47f2af949068a29240aa6754cc2c3558f808a4332ac6c1e7094d489e0c89226ab174f9475455898d8e1b2c2c351eb8b1e47aaac3c015004e05223fac0110fe956162f48e94ab0716ac34a8586ab03152c2a28d5caaff0a34a0c40038a96151c001557d890e385aabdc5d70b0d0e7601d95630ffe0e72abcc54b0a8e023c2e883f4aaef15d4301555f87da557cab6557580360522ab9ceb527ca38628b3d1671ce54c4e137916487df025c024931280071fdc3a588030fce0fbc001839caac7152c2a39562aadb151c2a2956ca3d711dc1cf91eb2ae3151c2a4863708a155be04b802aaad7151c2a484770c6e55ac442556d8db214a2ab5d1eb08a155a63a583b2aacf15242a2816d08e6134cab0881b104d0fb62a585470b9a0fb2ab2c82b09a5558e04583ee873700fc23c839b23d655862a38549022e114aaafc7f3106d5576091802a82fb014c1d9408da19e0234125817d0e914de6308851926f1050606f8140aab7199c33693d4aab31a4c396534b81424d2a991c0132645555e00a80230195)) (q (ReplayFast.packedGroup 6 0x1541e68fe907f2089c11684290b421ecc3fd83b487f34d4c20a810f082e40dc2ad84411fd2076c22b83f90ad3076c89d85b706fe0c721fcc20726a610542079033084a40c40298387084e107c0178055079a0e44725828d0852402c3d980890ff61d541d9811100560fe4249903508d615bcaa7864523621acc18e445786fe43da040c40f082a4d4c819841f028217e40404429a6a6105413f828d0103207c8054055882a4d4c20b9037081e40cc0408fad00aa3fa42d785c30ada5334138884b0f46433c40d838b08024fac26c945b08ae40d21c5c40f082a4d4c8198019014244ec805827f103d044e2ef84e9080101569a98415081e40cc02a8429020210fa02ad353082a02047d68417206e103c819838b2062169402a8113083e15a480585e301424d2c9f584d928b640d4249847326760ee22b4c41526a6105c81b80811f5a00dc1c590310226107c044840f20661d3413585688e9b01542d283870e9a1d3c1da91f507a63c022b4c42728b6138c8fa945b0222392c2b484430ab21d96aa784688b8b55943fc45699e02107c02a85a5006e03cc21b939f01621d9c3a583d30769044e9a98415071640c402a85a5070e02047d680371c8e103c81985f9201609ac04485cf087e03cc0868f0102da0f4c03b875f0ec2433c3a5808d0e921da440f83b5022602c4140828303321e5a1c5d353082a392c20b9037081e40cc2129357003201941fe84eb03d6156c21d4081882a4d4c207903301023fa41c5856901361714818842526ae00641fe409b813610a41fe45c5a6a6105420b90370716103c8198fe90b8a4f3432dc5750ada170a2e2c417082a4d4c81b855b1c96435c20790330ab215a47bf865b206a124c9a5900b011209ac3b295150b8a06548798f01005e0f4c88a87fd0eda02c4079843e8ecb01542d2841f07721ff43d58af10eca0532578d353082a01141198f008ecb0b1c8864569a6a6105420b90370ab61564207903309c613a427585310a6640d42b4841f084a40c42d2805509260ee40a587fd058e1eac8864569882a4d4c7259035025e103c81985f906ba15a48188055092617140f384a121e63c0401783d3222a343c66e8b751a461ff405594830eca07bc03b45c59c9615a49f390d70b8a05243fa8af1001e529caac94468b8b127c34887f50b8a0ffa2b4d3e729524d5ca51816503d50e2e9a984151fd2392c20b9037081e40cc1c584d909c613a481a85690b8e438481d863708e210ec20f84252062169402a849326aa0ee22b4c42708750e2e20a9353082e40dc2079033269614e480585cf1a3e0e2c379843b2076107c21285892062169402a8569206a4c2c9924569a0620e1c31b85688717347c9a98415081e40cc9a5900b0b9e105c81b85391efe392c32d90350716442439686ed2a2a40ec20f84250b1218dc81885a500aa15a62b484930e9e0ee2884c5e50e4216ac90786fa9a3f105c20a9353206e14e42f2873d1a3e1c8435386fa9a3f10549a9840f2066105c81b8e4b1efe14e439e865b206a0e2c9a5900b0b9e0224135853b032a1cb42ef86ed2a2a100481d84250032162431b90310b4a110c3cf80f323221d9c780802f0161196eaa79324810310549a98e4b082e40dc2079033040e16bc040903509c64c947bf856f2a9e19142ac85bf221214e2040c0811a3e196a997c4e92a29347e2d785c3082a11c4a66465b888a16bc2e19353082a3c0432d94cc80ff0434221855b00fd196e20a9353206a18dc2c4840f206615b499790310926014c1e9955d10de08cc11b8fe9204617d425085c71a3e1a8432d555d8e96206c1d98451083e13641fd5519884a0f1aa80c64109c611a2a66c5970b3240eaa4fc2d305c20b947d542d1a93e0b4416f902ea93f3f041658fae8ef705543bd832ca82307c4055924ca80b05e41b481a6a79715b42be867ca6a7166496853078b2a17fa8e2c48923894b0e96182cb219e1e8c88652538aa2494a8fdd20105892c6639993069627148c8bb4ad98ade17fa566c5af06930a4c89d42878b224d4a07ec0452ab903de07b81c501f907260e48b1683a31c341a441c9a3f62c541438a8f16262c640e48a7703a227e40f8829f154e45cc06c8339159a44ac3df877715b203e28fdc1d113f2072453b81f1050e2a3c8fd91690e760a7c9228aa6a3f70724adf8a76850f2c4c58c874523f62c541028286a3f707444fc81c914ee4f2c57b4b1395ee07444fc8b1716262a3c0e48a7723f62c549e5c5ed2457147413c51fb962e07444fc8b13151e072453b80a903e22bdc2f6926115ce18a4435877701f2036c2198b0496272c5c39b81d113f2072453b81f1053e2a9c06c8af7015648ac8964ad981562bda397c6c522e10746a0882a327962c640e8823b039229dc553823d15b24d8458b8b130e6e184c3979405163647ec1b894598bd645b49395405962e184c9e58b190e6e074411d82010e82540436291b7232a2b3415482eb0646086c34286fb060a1794a0287cca86f54648d753cb84021d14ab793cb15793e2e39994cc96c31d14100838283a350441518aa7162e184ca1b8b1b0e6647ec0e88201039229dc1b885eb03a62b645b0838322e61d1458c820d157a51647c55437854a2a3c0e88201232a2d8619a872e83a32c5c5b08b1b054a2a3c3a0820103a20a1eab7872e83a32c645b08b1b0e6e) (q (ReplayFast.packedGroup 6 0x52ce25484af11e952a626088eaa90741f42499076a29b09b444949d781564f4a4d5c4c11fd1262625f88e892df00a400f8025002e23924b2c3e92299236e1c78393209e4a5c46d896f098e259248ec38f072612840f3839128e61c9c21881e10e4213f40a9904f252e00a400f8025002e520c46488f111b623fc473837b097e130c47a88e126c610e447d88cf11ca229c308817b07d207c406d879691930e3c1c984a103ce0e44a3987270862078439084fd209e00a400b84c7098213144eb89ab13ba26249b18439029224744cd88c9026a02ac1f48f42a9070e3c1c984a103c20e44a39872109fa079c827929712ca26ec47489b106f63fa426785471366260c9b18439122622ec0f7817b12921deaa2dc6930d694ca60f2872c89b701042c984052652136aa23c6930635508e0c28354a82f0b5c99644598a92151c22c400d801a20241fa53cd8b16505a887d10f073d4e7e39087190d694e2e39e94b2a6ab52dc1c145d1811e1744a76533f8e421bea99dc47109bd49e693c855683a70d9c0e950a38a62428a98cd49f05a145b68b681b6a5f31cdc06d861123e149a6189822ca41f07e48fe51e78a96239a8e6c5e50c551b962f586e4a37b07641c1516d830a0b1288ec1fd232944263bb80faa1d30cec8b94ecb9d963b3a851c391072613d23c6d2750f1a4472408d217102221a2829c0ab2809413e3489472a06f04e432c81a4a06314cc818503583c2076c0dd503383ba0a7280fc26104de407a818c18724d1408e16282f2a0170e3c1c8860b0c2210c44cf4949871e0e4406c80db12913fa626684b51fd226ec34889ae9a470e3c1c9815502ae348a7f4c4b528e626ba723c0ef2145348e4b29297135d25264cf90a31291058e19c8693063a0c6c0f4816329e61cb268fc181028606ea5afc5e923f92bc62928b80959b166c3014a1585c20b42410ca8509962ed2409c72d09da1d923fdc6f50dde1cb229fc53f02551fe628f81f323cd1f7e1c783bd25f20ed23b4c5d30baa1cb2078d4a501e11a761de869d23791d8659c8a7d02722b1233bc56d0ced1d7e09690e48eab13046ca474d82c20ed2322c6670cda161a2d2c5a51f7a120c7e045a5890a121c83345a18d221a7419e45698e824cfa24ad04f08e2414a235cfcb08fe3f1a22bc48509063f72214c25904aa17841ac43f9a39a198a1dac69109450e2e04580b2850702fc3fa424b86824c6412542818dee569a135c51d23f90666887932a823745b4370410f821e01cc03a89ea821f28540378a8881a31a745af408189c652f202ac055079a10549a98417206e103c81983e507b23c0481880530102178c05085f926964fac20f84d9206a124c1d987f90ea6046c9a9841500aa0f94780840f2066105c81b80810142044ca118457011b08cc7f44081a6a6105402a83d920620f947808053021e0f347258417206e103c819900b04d60204055808d1fd2169406884e31efe026c09395012076066411a90228333392c1c0954f204e469423586db1f5a124417183b70fbe0dda068d353082a01541ec9031201602347f485a5010203cc1f28f0100a60f342f280a5206a124c1db87fd0f6a207c13f80b184fa0a9a046c41526a6022402a83d920620e1c1f28f0100a600bc0878e4b082e40dc2079033011a1ecc3fd88210eaa044406882950162136427184e9206a115c249811b8c6e11c422840b18b5e0f6481883e51e02014c1e680b121ce50a400c83fd0802107c2be9409076654c4249846b206902c672580d1052a0a4c1f28f01016217d411b9022816307ac04f93cd022602c2068c5af231e44ec00c806300be044c0f584eb279a3dfc058d4092ab21acc73e408d8b5e10549a9810f1c96105c81b840f20663e34214838b067e463c89d801b00c6017c0f584eb279a064c1a594088103173c044826b26a6105402a83d920620e1c1f28f0100a600bc1e68e47082e40dc207903301a21d7c3b090cf0e9602343a48769103e3e3408880b104fe0cfc0ca811b1fd202042d7918f076a0ecc935944109261a5c2d09034823743a488a82810506492424a84930f2e204c0cc811a876b043c20a93531c96105c81b840f206616bc2fa838b076a44ea068c41526a601541ec903107ca3c04029802f021e0f347258417206e103c819807702e6408c1198fe90bea0344a0493cd03d6017c56640d1a6a6105402a83e51e020f648188053005e0f3403b8173204608cc7f485af226a40ec35980d1219e1e8c41f902681a316bc20a93531c96105c81b840f206610a41c5918f0226556421380d0876b017c0f584eb0325043e2b483b526a610541fc8fe900ce01540878417206e156c8188441083e006c02881db079a103c81990cf0e9610a41d9918f0922124c1bf831d206a19142d0c4e308d515a620a9353081e40cc20b9037076a006408983f91fd2016c780810f0ab611042138457005e1e8c143902688af392c81d94cd21c246c21fcc41526a601541fc83d920610fe610c83b503ba076c02a83ad07ca01a21dad353082a0ed478083e500a90ed620a9353021e105c81b855b00aa0f3420790330882107c212903100a60ed4008801307f23fa422b84290f661fec1d98491092640d4271938b27d5115e2b4822687f34d4c03580a515e2013a1dac23326a610542079033021e105c81b855b088210948188053083e) (ReplayFast.packedGroup 6 0x22b403d806f1e0d084646a823f1282236c464894311420ca41088fd706760902108c20b040e0824810900f04223fc211fc8d5047e0ce419a88db03a2161400e80150632248415288ad00f601bc6358f22863308fc19a8241841a24fa11fc20b040e0c6c18c871b09b90846120823f055e0ab4108820f2641236e46a88db0416081c473894101a20ce44a584bb129d239e464894311ce24fc1af8921003a0054152807b115a01bc46d81d104160bec155833d0d623c12473c8db06763f5a46dc8c91286082c46d893f05e60bc4472895106d2241ca9e959691cb4474ac348db9192250c1b08363120e44744a841d1841619440e890a705e624fa0e8c1d111b624fa470c1f500de05d20e8c2e103a224fc47082a5041a2482470c1d1127e082c00e8207002a0b4c7f3823300f63bfa0e8c1d10f1f241c193c5730af654f42e041d19fae251c32888df127e23244a188d503a207bc589894483a31e2c3e9878f0f9624fc464894302f20654013801511aa051c1938323067225040aa82ab03a20c1a46fc20b06760bca193c20b040e511c17a8941127e0c9c15581331f512326105820911920d540ec83570e320e0c46dc8d50676253c26389469193082c10494230b0a15cc49f91b706aa07640f181e51192236c33e82d184160b4246dc01521bd233e7fd82331e45232649f820b004e00540a3949e86bb06441ae46e98672506a373c6e90e0a1b9a45fc1ef0a3e05bc92d48bb8e421c6c8de8358914f04d409b8b58911b2b142f58ac8902b06d43edc09724451e66130888c8f2f120c23890848b0711fc23e846d21110d7610582090d9e0d7207ac1f30a3a02ac07a457f89fa13dc36185428af3163c1cf457183f2493226ec1db0705111e31b847725790e4e349831e87234ffc7c79083081e3e1a1c6c3790e6e0e321c7d05f20da41942029072871b18443ed40c983ce10c203fc81b10de53aa014c8170fc60fa4a4e9214803f52fc4214017803e52dc00f8017209e1e6200fc38f0726005c25081db003e51cc38d855d209e23d44df89dc802f007c2c185710afe15e426e807f11d6270c00b92b31029005e03f89150afe15e42b8858311d6007c014838d002e0e4c4d78149026a3f547e3846d1f8901fe00f93cf296500968f0886a803f229c45f94b3003e009400b9301114e22fc06488cf21221e5c9b18ebd114e22fc064801f035a15341c68017071e26e44de89830bd225d4a1983cf00fe3cb2064c797114e22fc00f8025002e10e40648195036a40c49b19093086623a475e838d072637f44d4839113b217a44e9439187220e4c22383e9135612147e74797914e22fc3cb8195212625ba453c01f0b0615c41c68393209e1e5c0da88a726c619d444f89a1131d229e82789888f2f1e5c00f48159396131c4d74797804a005c9804495892a120c2379056803f007c3cb94b70f3313044c24797803e413c26ec5550b0615c42bf8579296652a44d740e581ca10c200fc9b30f32007c82784dd135d007e1c783910726007c4d788e9137651cc25088db1a46133c390872703c2079c1bd8983087213f421888bb136226e44cf898f03ea252480583e913421e5c0bd8912803f007c4e588ff119226444cd401f8b0600a400f8571004a15fc2bc8017071e0e441c984c7098623ac47094730942236c34087210e4e07840f3837b11f610e427e84310e6e229c47888e723ce23941f480db0c22485c40a87170d72240c48e82a911bd26ce4d994b31386413c4ee84c711e926b68b7823b04f926a64d685e9135126ae1c6838f07220e4ca414975871a0e3c1c99087092641e23ccc799299a233e25784b913051e6621c8433119e055c257854909fe0e441c9898f1372424c45d899f03e202ac06d8611135626c491390a312ea26f41bc81790f32414a4d5c17b07d237cc3cb48cf887210cc014801f004a005c1c88393114e239447388e913564d8c85188cf11e202ac22389c787d23e224d5c8e9003e005c014802511ca23ec248838d0726240c75e8f910bd205246fe4989935626fc4c488f4937f131c4df49ab93ba26ac47f49bf9fd226ca4d0c38f28e61c9c1c883930942079c21881e10e4213f44d8899f137213844de49919d7a160c2b8838d0726131c33a89e72a2a278a489d363119e244c1c78393094207841c894730e4213f4464854091bf0e3ca39872707220e4c25081e70862078439084fd11b60dec340904f09fe23fc47888e711f61cdc30887db06b2237a4c2c4bf11fd22fe4d7955d1386137645f891526c6273c81889bf0d72264427f85830ae215fc1c6857907220e4c4e38ebd0bd21ccca7186512a86224447587e32a0e13742379080917f55744e189af0b0615c42bf857911d613144c289c7087222fc4c88b190866268258cc1f10156184406d8b1901f2273c3b790a3101e26fc1f49216aabb26bc2c185710afe15e4a54506f881241baa8ac5e929c541c6838846f20cd541e26084c5138626148188433137e26441f489a0a9db07d40379232a99b23a4848c4ab11c13e4681884331d7a4244478838d07260fa44cf89a9088e17a47c88409210d42461c68391072642442f495071f12105483e5091871e0e441c99090a1270e3c1c88393095e12e4489898320624d8c4d8898f086626f44dc8ebd133e17a41f49091a126124c84854b3a96626cca5bcfe911d1))))) (q (q (q (ReplayFast.packedGroup 6 0x97c105820901e246dc0e889190c2622b445088b729f60cd4466891b0646242c46dc21b02aa1a14a6848ad83a2081c1048fe10436244c485487b84be082c10480f1236e008c00a80c706ba245c454887b114222dc45648cb841253fa43dc2091eba02b4488435d84120d947ae80a9015e22d2108c21b03a1051e204803b258903c60e8820b004e081c104801501e20a941ae8211127a086c43d9423120a239c475892306de04cc0a38f9a90f703c4152821103a20d7410d820b040e249c473887b124623261558fe684230d7410885730b0203c4152860103a2081c10488c90bd6240410d88da919323241ae85730b0203c4152860103a2081c104897f043608f47f0826f1fc923261ae85730b0203c4152860103a2081c104821b11960d7407882a50ae6160430082111192082c1049423123e0dac473895e9193082c104942305f6081c2f588c911ea236e1308fe491930744103821b1ff10d760e882110c2603c4152820b041223241ae942311b6259c4858971124a144c1b8873328b1232610885730b0203c41528601119225c449288fb0bd62402464c0f1054a082c10380d11192234449988ff122b12ec49d48ff8416081c47f49138ae6081c2bd82091fc208c4460900e919315cc2c080f1054a18040e88207041224544bf823d122653647f088f11191244e07882a50416244a48ac5730b0203c415286010422082c2f58901122721ec45b83352b612406103820929b23fe408182331e4108462b9858101e20a9430081d10412279449c8211043625ac46d897b047a0d9c47894d9119308c408188c891b7082c103820906ae0d5439094508423082c1038209042225eca11891906e2232e7f082651ff108460e88207041208f41b38fe081e30744105820701e2236c10888cb13ca07e4480806f096a48cc4e680d112e108463c780f111b6244c462821113a20d744bd8fd7041622dc47b895b00de0cbc1b18eff11920aac4b5421183f2074406c8545041615cc103857b0b8222dc47b895b00de0cbc1088eed288e086c4b5421192b623dc2bd85730b8207441be820b004e005489a833926b225ac097814702aa49dc108817f12f5244e07888db0632244c48a81d10c2622940fb8b5f116924760bc9036922b146c45a491383a2184c39a80d903f249148ee9275255e13fc47780a5120f47bc07c48ef83a20364309820904fa1794315886b0eee308447788cd120707f44ae48ff8672511a47dc97106ce258247ac1d106e2086c48548f1840e08241198fe091d716142b985810af6234a078c319040a45cc2a681d104fe1614013801d0ae616042bd82090bfe23ac13e85c10b860ce435593cf0a6606b41ec843328ae05a407847ad843644ac3d6823891d715cc2c082090bfe237ea48827c91b7277c46d88df11d32564473c8b71fad237e105820906c60dbc4bc9423122d236e461801d040e005446d88d500f63bba46dc06f11e523560e8801d002a086c118823312d201ec464c5730af63c1c460c3390b810c660e8827f054d07460e882a3063122dea9e820b0676561c17848ad919a133448d48a1914222b4493836b121922b61af836112092286491895506ca242243dc87b124625541b3895e90f721ec1b1836d124d21ee49e835f12fd2066105820701a216142b985810af6511c4e0431b84160824a11941f2a7a0d2c47788dd11b249bc46b431983a20c6418d84408dcb3184440431b83a20c6c14f86e490233d3c1198ecc8f1f007400a807a8dcb18bc2c0831900460ffc2b995570c061b943c7881926c621ec4508905015a2042450c319015607c4408892f126a184406d83e9190521ee45588a9015e20462f68810903315cc00a8531218204aa408c20910311e3e2c085730c06555c01183ff118a269c49c80ad0b0a009c2b98209002a43044da812b1c7611bc29889d108d2271a372c2090dca231449c89e5015a17bc40c46e58f1e204418c820b041221ec45b88cb0c221ccc9e8886b10c61f8c42f88a11152508c45c88b30a420d9c37248a18e66149c4b283710dca23041ae88b290f7082405688199ec609847bc48118f1e0c642c285730b0215ec455892f127a036c39992a310d61ddc61088d28f1f17b42f4893c8c5f15cc2bd862e863715cc2bd831b0c5f10e42e1431b916a07443179491132e24440e88585004e15cc2c08209002a0c6c4ce873f0f1e1cdc4cc93cf053e08144c690c10a62180c496956f1c7611a4054814f090a11bc7a2478f9222074418c898b0c22036c104878f125a512c40c478f853e074218dc1d10632262c30880db04121b4c9328ec1063518be18c898b0ae600549e785330a6e264c4ce898d2182265c7608611053e1ccc1049557125a17ac9e88e3b10c6120c42f9542863709f4496431981de188475142e787d22042120c5730b02180a11fd07505a640aa108c20b0412508a0e8c211047e250446d81d11192250c105902f055624fc46f8fd6842323541088205129a13044a34211842225442bd91352329084611f894111b6074446489430b0a082c2b986d3042224fc155867d205d08463c788c91286090446a88db02f207bc10891410c5e251a120c23f12820ca446a421190f608fc4a088d503a20844120893f0676253c39892a0848308fc4a088db03a223244a182e7128d0846108892111aa236c00e8015054a) (ReplayFast.packedGroup 6 0x740fd81d10b0a15ec00a815b09fe14d486089312a6624d4a31892f086a24a41cb8f5f203a103c80d41c382b2009c49685810ae6180c105820901e246dc4938023003a07ec0e885850af600540e1815b09fe14d48608931126a518c497843512520e5c81c80551ed1070e085801c804f056400e81d10ae61604013823d0c06042c104944b1195009e0138159003a082c10480f1236e15cc2c0860312e617b408582611195009e00e810b132e0564011801d03f603c42c280270ae6160400a824102b614d423490c102b2008c10480f10af624e44da911d226a3d820adc1bf037a42b409590bf0e010566152801c829f14d46b8401d803a031e0e8820b041203c48db88b301b225ec063896122561efc3bb8c2111b9031e011820b041203c48db820701a20d2c145401d91ce03c4011911d0416081c00e80c7029e25ac068834b138a278425d88f6829f074410582070af6053a063c0f10046447400e81d10416081c2bd80c701ba22c40a7c2ab04360b8489a8fee81bb008c105820701a20d2c45e88c709762292063c01d018e1a847eb40c7804603c43a081fd07de031c06e81f511fa008c1a588d881bb008c078874103fa0fbc06380dd03a203641be820b040e27544b6854702fe03444e488fd02ae497c61040dd804603c43a081fd07de031c0e8834b019f259c4b1875b26c625a2063c01703a203642c2857b0ae61604a9980f10046447419182ab018e0aac0e8837d0416081c104821b225638747ef8feb0f761efc12282430686085410983890f96075c182815b02b21a2434391b4818f074406c80f10046447419181c3043644aca648302803b074445780d912b603c4011911d0646239400e895280f71cec2b84023829e033c01180dd041615ec8b980c700f6242489a8a14829f033c105820901e246dc2b9857b054a22b445040cf81ba18bc06788df03a2008c48c88a901b21794314886b0eee308446640cf804624142b985810412033c15640c7804622a4105820901e246dc48680dd03a2081cad0878f121609ac466407b804e00540a740238046087447388af00f6161410580270ae6005445c814f02723eac16982c905a2530c358867a80f7008c10e820b041203c48db88b30ae615ec1b088ad115d008e15280dd0046031c03d8437125d031e06e80f1019e082c10491b703a2081ca2580c7055e22847a5821b2b422582157c5730b020824156c60329b1031e0e885730b02082411e83650c06406203dc92d0416082407891b7124e07442b985810c06084449a851128c5008e10e820b041203c48db81d10046005445588b3018e01ea10ec0f3063203748b980f30a9a03c40e8827f0ae616042bd88df235e170c35593cf0ff610cc31142118e7e087203dc23d06b9007689587bb0f96074410d80f3003a005403d88d704220d04a58428b92ee237425d897c84d7086c037821106823baa108c1d1040e082410d806f1dd10376105820901e246dc0e8837d040e21ec46980dd04220a941358979122e230c1a1834103e20d8410d80d912b2387445b89db0ef623ca135c26b11a60abc2a282a50422037443d820b041203c48db81d106fa25ec48c88c506860d041b080d912b622dc4f0877b11ed09ae2d3873b03a2184c46982af01ba17948fe826b0be224440d0924c84d7234c15782a503a2184c2f291fd09fe09ec39d851d0a0623bc454421184220374105820901e246dc4bc891712d20d844ac833511a9084606e820b041203c48db88e512c223ec45b896d099a236206ec8d311ca0374108820b041203c48db8961121605e415288b112d61cec44b89628423234c06e820b041203c48db81d104220a9445990d312f508460e8820b040e08447f382ab04d6184c473895a84d7082c10382111fce0aac43d8347068a074446980dd055e15141be826b05160ab43df87bd03ae0c0438b426b91a6037415781d101b2169c2f285f1054a22a413588c48be30a9445a45a791ea234a157c1f903e60a9445442ad8e721cec4f088b712b5037646988e512d221ec0e8820b041203c48db89790486245c4788915048a228c12f86d3003a081c00a827b04363f9c7fc82af055a0aac06e91051ddd03762c681d1043600cc10b87a30f4a1d243cf885901ba014c30a86890be244ac3e085a6922b0744103821b1ea123c64ca80ab054a230a472c8ff1fad2356078820b11ca0bc2469c8d5126e16142b985810af624c426088d291d307cc8b448db922a234246ac87b03a208f4105820901e246dc2b9857b041a22b44aa487b90f6082c10480f1236e236c15288f112f2245c46a836111d12356103820911aa3f8246dc20b041203c48db81d104fe081c15389390402184c8ca88db11423f84489821b1249236e19181d1116e0cd4468893b11b62492478c20b041203c48db81d1054a23c44bd88b30c261cec8b7914510c2473447a48f1803a005403d81d10ae6081c2bd820911e23ba477b821b04623bd42e08339116e23ea478c1d1041615cc103857b041223c42e088b711fe23ec10d8fdf055622bc03788d691f7242c1b0895291eb0a9446fc20911bd21ee105820901e246dc43d897904be082c10480f1236e23d445088b711ba13344be48f583a2081c10488f51fc121ee104820710f60d947f081d111eb086c2b9857b041a244c475c953115b22dc2e0487b90f6)) (q (ReplayFast.packedGroup 6 0x237635086b10b92164401981e52552224c8ad87ed04be18e431b88550cca1b4c48c826f0c0a237248cce7926fe39122e4c1e51d36224c2e48e828aa74ef42a98e9b1c3611bc9b68eb88aa74ef424184712732383a03bc1e50a9a154464a8c91096a2442000c1e5116a15342a9816d00022aec5618ac5278a01da48bd3dd122b12a42608ae891fb15342a888ef9a26343c25a8ae691ab15342a983cd08750f166e088d5079a0f4c1e28e5e91ab23bc2a888fd122a23548ce8ae91cca0f149d048fd91de235447e83df1cb523f60f2859322f639948ce937f1ce223f472148ef9c0e4db4732871f0a9a15443948d7d0d6a395c9a98e5b08de23bc0f288b50806224c13793831cd923f62c788fc922b1c7c2a685510e521ad47c149138e3e15342a88729119924460f2854d0aa2243655e8ac3120312a455f48ef91de07a247bc1e51b8e456c6ee48f18aa2153c6de91511ba107a61e683c51b960f5474341e583ca07a4472c6b10e4b15342a88d7c83cb23c416388e51ca63a0c16f8e1b02424fa40f28ddc8b93097c13782611d8a39042ca935083cb239474182df1c3623c472981e9058e1c940f282330b9238ba472c2e111e239141728e0b02420b1c9f482e111e239140f488f70616239247bc2e105ca382c4788e4502420b1c93682c10aee23dc11488e491ef1c940f2835b051a23922e4c30b231e4edc93641e9920207a473882e11cad082e010825a83d323dc2cb890111e2390c321820b058e22d4201872503d215342a881e50e5242c4090936b26360c7c95f835b1cda172433e85af1bd209c400b82510f3d23c616582a911e2240472b82c70d62242e2cb890998d615dc2e0490186464df247ec2d5239123ee1328dd491ef4eec70382d71c1523d6086940688ab124c46f92e108a923c69ca8e830596394a477c3d3079e371a475c5af0b85239e1468275054d0f162a885530789239670f82331b85237e249911491bb15442a78e5122a23ada46dc10b054d2366007957491ab05b40b78dc091a7036c30885eb22e9233635a8d7c91972fec2828bf2918b145c2808c06916b22d446285511193453c57c84c11a75231e2638d50918b153457e85511a8e12bc69f48bd917a145c2808d4c917b35142828d3c917715f42b78602916b22f445a88bb07be230e2a68553087522f62a685530876101420683df274e37ba45ad367116922ee7458413274e37da45cc00f261922de31b86391d1e4dfc72548b58a9e154c8a49381116a3a5c20b8dee916b10442098e00850b18842a9828489bb3d2c7f082631ea10c7619a88bb251e0c7438c84dc91671d1426e8e7c916312f42628afc915f0ceca7d48ad8022458a455c043193122a63388669051522964528aa7099a3122452c4bf09822ac2451d41924d522860fa929d25fe03e2367c12105da0532331c6390b121b6c2e7866310de433c3e1824a87f3164c020847707f1174620385d1265504f609e8161094106460c886cf26c20d642f181c1244d225e144870f2479221e054924690f71ccc2f492b6909b1a4435a47d58e7618b23e0c40108611ef628e89d68f734504aa347a58b2e19f23cfd50d2a162a542578bfc8f2f01949ed478f8b7a16ec145477b8a2649722f1c0a10bc609623adc0ed00551d2635d891c8e2f031405f82ac8e071904a1d91968d2b07e48f246898b2e190435882ef0cf504f624f926b0d2a0b02000c001001204f2343c57b0b5e16b4034802a8c8b1b0c37d40298a1e1844014462f8a362d7a30ec1f500e247e4a8f46158b5e081c2cb86ad21c218fc2f0828a8b6316c4a944017802e1912304c017298103f600b80fc8be3005cad445a7802e38222c3c0172b11161600b9582831f005c0c74581802e39a22b8c017158d136e00b953a88eb005ca9f4461802e48ba1d7c0172ab50e7600b93d486bb005c9f040e1802e03821a3c01725490d1600b911a8687005c8c14327802e328218dc01721150c6600b8702860b005c4434303802e457a180c017228d0b4600b913c855f005c85b42ad802e1822015c01700550a2e00b8586850f143c30885e90e661ae401488910dc109ae1b1926e848b14cc9e74243a6de04c2120c40f082a3ff210ec21d11b20cbc4a9421d86520c9446b42158e660eba109c47f0f2d070e23a84da82c71d140b1418b88120e720adc6492b79056601c828681e3163c8e240eb84ee4a0206ec18b08c1033e00b827f03a203aa063c5b12519009e0f9884c80471874a3c401d830252d200ac01d002a074410382090046009c11e821b1fc1009e0118027054a007400a81d10416081c10d8fe70556239c49140238046009c152801d03a2082c10380c701a20d2c067823d11b624ca067c0c7002a244a063c027054a15cc2bd8925041a23aa013c0c70046007400a81d10416081c193895b11ca009c4b540c78046031c1a58fd6818f03c401181d1018e07f43a083ef003a033c00b85850af615cc01180f103fa1d041f785812a66031c19381d101b203c4011801501ba44ac3df87b92a721ddc3ea813118420c6a06ec01d002a07441058207004d031e00e8023002a07441058207064e037445788b1004f086c464401d818e082c10480f1236e25ec4b980150ae6160415289270c0617b44804015803a042c00b81590416082407891b7004e249c0e18341125a16042b986030046) (ReplayFast.packedGroup 6 0x1cdc8ff469d8d3a49aa396c5d30e590d1ea4383469c0314845d34df79b82148c5cb4225a1ee0894a3849af85be0b847dd496d88fa26ba235c96d08d537ce9b09150935f120c4d74915897a24526f7c575003244ea230d48708c137a61e9904c9bbb1d8c2514dd991622bda293cf09082a3c4a291c5230a4e362a15dc2bb06a9374638086450a75372e6e58ed3080e3b526e5c41508123cc26e3c09d04b937062aa92891b81370e09387649b8310f428b8519170d007e39a801f0aad36f6154928292ff25fc1fc4db3a83e300a6d7c6eb07f1369e04f83fc9933190417b482190422efa5eacbc904362eba258c4b1193124aea37892b152a13145ea4d4d8d860fe2258c4b11a9a12e45fe44b189622a526c8ca9b0a362a2a5d4c21b17524a726b8c143028a00aa258ca9109622a226a6cc990962132c5484d2fa46a3c5a691c23704623bba650cedf04663e6a64cca8917aa12d45e94c83a172085a5d4d4c923e5228e45180d08a17142c6014ba59d9e098c77b4b5f85ee119c44f4b4d86a204a41624b1992ce07aa33ac59b0ce92c4e8b682f696231da44544ae9955a086c5684ac7843647ca33ac63f0ce9279e00a80170df52796132826f1fc11a7e34f8efa93c74d346a149e184ca09bc77b49dfa9b209b4adc49dd8ad615dc33a469f84c23c82157c2ad055e1a7a4edd01504c241224eccfe504c23fe24ebc5e104ad27569358d7c93a709b47b849d184de09c47b649cf9eea103c85549cda9fa09c41328f5a8d3f16ac34f49cb8c7e1c7c17b49c98c960bca4e3cda11ade33c4a318c4e938b07d450849c387aa0f4c83d49c1899a32524dfc4fb0a0d26f636686c90f1d26ee2ca860293731c9489a49518b5e24744a849b58e721cc46d349b3969a29bc09c8a9c9363227c0e449af92da3f6a4d5c097086126a62628c94934f25ec94f45138bd6144a4d0c7270e3a1ad23afc75f21ed267e2d69550933b128434f499b8ed218024cccb2d02662e8a4b3c01912cd265e3b191928ec32ce43b08b16932717ac68a4991923a089a4c7c1fb0371263634b83f89317232469f49898e8a0fe24c2c73d0e51260e2a8822c827b070409e497fa4a61a64145497d8afa096a4bdc17302de3b924bcc587246125de1568d7c92eb52bc7e849739e823d1c2038f4292e336246c8851f173525be5d48517174925b62428487090242321e3c5b1078d1a5e34d8697051525ae12d857d058925a62ef83f88d5f494c8d346a98d521abc1fc41c3a136423c84b9045038642724b3c02102d125969e7844092c71c7c33f4961802a0b444aa46078ed21fec3034387870e0e24834495f8b6e49a24aec94b0c01256e7dc848120b12566a678f0692ab19bc4a9c73d0df525461168571055e07aa4a7c1b3035a07aa025c04b2801253682582e51f61252e23a8302929310c422049478096032a117c30b045d2516419835c9287025c0654941820e03fc0f5493f927e25044f7813913d1250609a8137141124fe4fc8a390266283a0c7c18f09f124f601b877f0ed64fe249dc12502d124e62c685911fb924de15684a0871700e41c541e984e207a249ac71f058124ce17082cb208113c6278932889f7161c27d435386a609720c9c6c3032524be9b094bc925b1614a36431d856a0c72289c17b0e660dc42899273240647a2494c25326c10f762ca83dc924f1cfc298855c924b126427284e712470fe400093de8dab1cc438686d50d4924862c99448819f033c14e491f851a178a48ec06300be07aa03cc05900f2246e02b85529233506c23349138b1e474a488c2d5278523f6010814c91ef06a40f548f1813a07aa476c1fd23a1239617293ee860b0c1498347978b2a0c14a89400180021e5a46ec001193122ae00088aa8c2b000430a45b1800216c246ac0011a5d1da6000876890270004409476580021d923fdc0010ff52336000940a918700048fd461f8002187a45bc001284d22d600088ec90e70004a934781800252923b1c0012a9d18fe000863e8e5b0004a87472980025562392c00127cd1c7e00092008cc30004943434580020d12093c001024d0c9e0008326862b000418a45c9800248122d1c0012385154e00090fe8aa300048cd431980020c622a7c00122b90c0e00083028a9b000487044d78002437a201c00121ad0fe6000872c83d700040f543cb88ea1ad21e2c0010f2e0f1a000c8f500010eae2608c9c83d3443401c92c083cb15dc2b785c283bf124c0b78abe80ef05bc5884001875600040ef8dc680030004191871f0a9a154439488cd00820eac0008231079623540f2919d1ba211bc95487e70fe2206c3c093c125fa36f46d982ed00ed077e45a840303be07a21dbc63707f10eae0008173064622d4201854d0aa21ca42a78d7d12224e2c29c41e980020c8c4894001878a00040f488e51bb907a62a6855103d236cc24391b311aa23f41d586390c6e23c21d5c65107be135a0f4c5910ca207949b68dd10c6e11c41db866110ea1eac1d58dc703d2135a1d5c1e5116a100c1d593911b5e44346ec44d79b8e010447b43b78a9a15448d941e9872a0f3c0f44001878a230c000872482e315bc2e0400186761a8446a81e5116a1544358803307be154c2e4859111ba22dc330886f10e61d2c3bf8763105a08cc71180530002383c9b68e8f09ae124c0b883b709a2327c8b485a326e9))) (q (q (ReplayFast.packedGroup 6 0xedc4b09293253d28ee3aa85eb1b1612bc6cc49618cca0f341db821d07be25842488a3b1b0e4a4c4794a3b879a1a8451d915511e528ee6c584d10bd620ac3f68a3a92c31a84163875512c23da42f587451e26417482886b529e21a3431b919920a925862578d990bd623ce82e848320a10ede10e938b0d220edc58e88f315da12ae2558b1491e70edc479821d27161a4c347868d0e4219bc39e94e50b7a1e3c457937b054e07640ee89610bb20a741ad89830036408a1dbc21d27161a3c1db85c30b2a4cca332c605076f08749c586910d260edc1948495999212bc66743b7843a4e2c3908955043a4e2c348868d0cde0be433786d3079a0b1c8cc9391092a199478a8f0f076e3c22332c06f29f6297a32fc6650ac6197a51dcf1320ba4fb4828499ba46e23823bdc5eb0e661dea4abce93231d243625f8af691af0834098421d843a300410e820d11ae2b0c09884bf1579235e10e820d026213342638c94911b12fc0e447cda72e429a3afd409137512f604a83ab85225282012c0250c510896542806f1425087611286a7097a16ec2de8015043a199c46b8302843b087425e83ab0449186e7cc82331db908963a2821d04490eae3cf87a50c820f64ac842258d6a1a443cf421d844a12f42de85bb07561a9c10687cd043a24345618ac50c3644741818abd0ebe29c230dc20d044a1d1425e85bd0b760eac35387cd121a2b0c4cd888d1fe6406430d490d865231742608c5891ff17ac7f947cd875623fc25e85bd0f9a1c8c0b1864311af0d0c40ccb61054d204648e921c8f9b12f42de88ff0b763fa2345d21d003655321d5c745044a4e7c4d086b50e521a441d5890d0652317425a8c5a87571d143948691064a0cbc5688acf09523a8a112c68b041a12f41d58ac311ae2b14112866d223a2af453884a9157e1a442dd83030ebf4de41d78aba844b08341d5888d0e8a1a2c25e85bd0d4e16ec4cd8ff3121a089480c461b957e12a455e43ab8e8a1a2c10684bd075612d4260861b0cce19b488e89571922052c34882250b761e3c18190190ed217747f9826522fd186e1d584c1096a1d14345820d097a16f435385bb133632441129019192e3fcc2f58c9a87571a2c10684bd0c36447464a8b5d02960eac09a82251dba16ec80c82331f31186e6538cab0bd61d142de86a713363c4c0378b61147508962de881928363a4c87b875f21ca08949c4861b137a1532345c20d273e26843a286b50e521a043488c9f20362b0c55a8abf02ba1a2c88e8a7116c227bc05487cd0612086406688108f9b1f3c3e6884910ce477431484ff0bca1be2345c73b159222343458a9d054627bc13c851b1571406e3a286b50d220eac9d6869107563252345c6130436189c3458308a0331d74a1495309fd31ab43538fe8a01f1a44805c7450d6931ce872875d093e12842db9428897b24ac25e820d18e53fb67f6826f1ffb08cc7f84fed8bca3f7a25ec4bd12553fae1ea83cf1e1512f610684bc9fd30c0c31f87a494c72d8422149a98b2e1ab4353948b0b860fe42d786011fe512f625e89a9158512f625e8a629fcb17ac3144c7398e62adc2608c6e9fc316b42e14fdf9e0e09bc7894fdb82520d6a7ead04704de4162161c12505853f467b6827120913f3e46182c50ade53124b6c9bd06ad11ae4b6846a94c7132c55e4a5d94ba27e425d8a629f8f1da49834fc39b3212bc5984fab82aa33127cdd1a3008a06c40d588dc9f232e7c2578a7a93bf512c4ef498b827204dc53a48c99192262a7c7c2e11f130b2c81d4f8383ee475c8b44f7588e23e027b8c48308e24182464c8c91a8e12bc57e4f699b16452c6bf4f658e761ccc6c54f639afe14146bb4e1f83c2387a7b0d5051aa13d7e02188ad01953d766488c95096a2af27adc2df26593d3e16188331169336e1948cda97b3100c0a649758e861cfc33c44b7896e2f624b9c97312ea103c20a8fc28c03166c3b486eb0c011d563aa8f64993f329c56284b5193d0fee4b483fa9e9b17a46c54f4b89e2370a7a2cc7f09962ae2092c129024a07aa7a1c96908013d0689b8f2d8ef24a8a77dc5db0bbe153ca044eeb85b64e326a6c7411a9925a62ed89689cd3529c7344ee989c6119233bc6772b4d3b4e0fd91d09d8b4f2cad349838e52260a75ecbcf1d732f8c2658a8a875712bc1d54eb78bc217743544ea3865e072274dc56b25e92f665e98a8909762f6274bcf4d00aa3fb2747c65b260d3a2e23a938a9d0f196c4dd4e83884a4b8c9fd4e798e7a1bf2738d4571af939b6acf934a9cd320d41fc4e65a94e044c1fc4e5f8a6a06fa72dc72d137537661a692f705890d1e3498346916322c46ec84cb1a7d395e0b89592963f138ca8d47558eaa2c7c5964755895e1d52729c1851b8d2ffe54b8bff095e2fda728d34b2b3e4b92725c4a5093e0584a804e458e4e1c8c327839c927b066c49e41718aee05c25cacb97172a12d453b4e43a2f21542720c56b2aed38ee87294bd11452b662be8ad89c5f004c8d042b5856a0d5a711c2e12469387e0ed81b680f3006403c4663859e198a3a4c3630e91160600a85809c3b523ca0a45238a3a148a182c5d5060923ee2c688fa936b1cdc4da48b3867222ca70dc04125512d363258b4c81bb1b1c06e49a38b2e268a707c54922f900361c4800c8fbf1f7ca984e0b8e66046a704c1ef249532c601a8cb09c0f) (ReplayFast.packedGroup 6 0x319e6428b5906d2319a7ebc83313953f56396930696db2e9c1b18b6c9fa3308c5208caf1956434c6314f7785c20b2c821475d86361d74723492f925e4b2a64cd4bd193211a264ecc9d095e2b0a15ac6cd0569064e11485510d8a08a411389910aa2006400d81929ec72e5c0548a5e841717841a7820b11852bc62c384fc943b28740558b44910f07e444345c99b822bc46a942518b92094418a4ee385a21bea765c00103d60f14074802a91e3026447843158b920c52764c12111693a2e2628def89862c02454c34f115137a6acf85388d3f278434f4ddd92d244a24e4c9c9139926ae04889aa9b1306d49114d278a4e3b32681c1f113fd327e0fc81f313d112ce5918b3109662cda62dcaf5245a2a8a4f1c9e329b6130425f8b0097bb4c2484f4461818a02fc2304ba5933e0a2c2c28ddc959f3c541728edc957f1d8c2314a3b8c7e564a128c2510515273617992f105f126a67f58de91e11245e0a183188c2b49ac30a48ef922e23ba4c4c131097e131c5614983942e01bc545497b80de07d430880db0e6647c24b0cbe5076e2f724adc6f70c092066085881892b3256405780ad141d25665be80a914a523fe9b18604915317843684819836a0332346c1250581041e8b981068ccb16b421846238412264c4548fe88a7b0fe43928622843b188472380ef2a45041e083892b0a7a0f642de85bb020e005410e879f0d2254c4807938b03c219a435688a92a7a515c4b48587244914f60838c008a0f1c9414543478b3246c218dc62101de0a7218acf7705150bc6146822d063a095c6f78254853346540ec918a845b0a348dd4107868e1994083822d0b2e46c47f9826f1a4508b60838fd7281219941a3821d045a0a647f982f912f6279411a89e0853308b433288ff068d08b610e8665020e0a642d794090fca273417c82f30092048418d810b054e0bc49e381fd0352429418a822c85e30874083866512b20a66a0489df26920a349fb41078cca0a6410e895b002a1a344c485970d4e19a41788ff310320d0c2a68961012a264c454878f04b616b49eb834f2b3e515c08342f1843a262433485970cca1a3400a895b0b5e0a2c4c98819052a15342c3953d068e0a6410e94950a7a0bc4a5e8c731306141c80f82371e3d262610e895b2a7a25664ac82f8930712d4260817302de3d8c771495b868e19944ad49618e8a2d841c19033054d256e4ef895b11ff23fc7f9495b851a206247fc231046e09c476445d99d9609b45d2404b8216012a1a3ca3b159e165c2ec821d05e23f7c47f8643068e50248d885c11fe616ac08582a712c2025412d834f0c3e1d04ac94347959e165c1a389a90b8616bc7f64347959e08742ec82f10c8628ec47f80150f1e0d1c04a83ab13110d1e5678a3b002a08742ec82f10c861e3c55f8fed0b762b3c10e866f0d5a28ec47f85d90b2e00541a3953d16c2256c15393850b0e0a544c14a3b843a0054567859714761764178875f0c861a9c35687690f1d2b3e2ec82f9043928ee2e3865b1d1656ba4edc483090a3eea4e9c915039127462cb85c0939b0a5446d495b839214f4283895b04ca404a4d3c78f132717744c4c5e10a99255e48c92ca8bb308742ec94091fae1d7c47f895712f7471c4bd8143292925ee04a80490056042c2a981651af9255e2ec875f1fbe276c4ab85972362258611989e492af17643af895713b6340c47f834712c206d4a1087011faa17ac23e8b1a92c308742ec875f11fe256602494f88bb308742ec88ff2a7a52524abd0c311ff27444e98fd091e7042c473474da9f60a9a1a3c665068e269c1378958858b049416243478cca0a6426084cd068e35f47ef88ff2356042c4e8468f8fea096a1a3c2990982132c347874d068e26a44c993d68e9b0a6426084b509964e7c4d083471a1e1a444c443478cca0d1c0078049139a27449a48ff2868f19942dd868f0532130410e953d219a05241a3874d1fe63da4083c5eb0ea903fe07f810708051a3e332821d0d1b4e2c39e866f267d199610e875f0bb2181433782f88bb318142ca821d2716539433787210d1a1a3c34980151cf20bcc4a581210bb20b149b092850a750ede03781f525f10a6614c83b71cae0a641db85970b8216b42d58171092b35f4a2b86c30e821c921dbc3b70532255c5968b2f0cca125459885eb12c223cc58a49618d4608dc79c4957876e0a6433284951afa50844ab85eb11fe0ccc0b98d891e72120c79449579b16131c6d448ff9fe641244ab828d04c24052394cda90976366224ac299092919961db82992812087417c82f3024244742b487f528ee096c4ef4615a852129224ac3df0b8d0ede3af8299843a0edc14c8b2d16622c54a9e85eb0c52218c42f8a7b092a0dc429284870dcd12562f5862910d61ddc3c98a7b0a4a440c5b089fe868f1fd40a4801b068e08b214cc3b7043a125432d93d92b5e19942f586150e520a6230ac3b7092a4f6433285eb0cb656bc30a87298d2226a480546659a4e13146c3461594763c4c03a93bf1a2512561db821d0b7619940b983290c0a0a64807849512f6185466b85eb19a51856a0d926b2afe278224ac2ed21ee406466b88ff19a50a661948173147625eca9e87f5092a3fcc34f82990c2912569cf89a10e8a1ca424a4665843a258433285bb076e00544549293157f3fcc8248261202a177430a49618cca)) (q (ReplayFast.packedGroup 6 0x17f63758725002d0b5e80782d70c11008e00a80230e8a25342fd85fd079525360118745070607748b98ad90b7a4b244a641518fea43340a895ba9c1f140c28d8d848f9b1f3414c48d38e66234a2d3d2db0b4d376604e8dd8829f061c0a74c9f87b63a0a331c2690cc50a5e02f8296877b1a641de464f8aaa193a5dbc27b263d279e0618ed28537177414d4951840e25424e4c1f123d927061bd8e0e8be3166c2f849af8e7a279a27dc4fb0ade46620cfc9890342067c79e499d86d60dbc5fd498d97762d6c1b88c9a85830b047ed82be93133ec4823819d1ed90af609094131c860af24a6c01506ba40a2451c0ab1431007600e875e8417082c1fc469783ee327a094c2c1057e04a48c5464781522eda29bc0ad14110a6e14d9468845f0eec723401d84f61a5c7bb822f1c3e008c0df88ed03fa0cd417b801d25962b6432385370e820a7c7eb94cb1af91a5e117911d2a49008e01195248c130b6c83a4299a01626bc4a64023845e17f414c802d1eee4304007874104f606fc377853703fa41fc70f8277231a0a7c2fe85fb002a0cf434b898d29ea0c847a780231af915de098898913810a6688e822faa4a15dc2ce829904ee228c117919503b2076c8c591df0c1115dea92802d053209dc45185fd232a07640ed918b0aee18262e091b102e216ac4cf831f057e4c64121457782960a664518299045e2b6419a8e9b070200b42ce85ff298a3ddc4ce82f6853354948ca81db04ee0a642fe85770e4227248d8831e8aef46540ed81d904ee0a642fe8741053e228c00a85770c12273434d8551063d15de37e82f30e3e20cc2bb864d002a109c578853aa0531104811c3d9086140663108440a01f416c823500b85b20b5c16d8fc09fef078c2bf48a3914654927bdc0db1ef5228e39f93cf0dde3e22312c7370c491a7609282bc845f3fdc2fd802d0b3a0a7c6be869d24d608bc4514ff7867a3ddc01683350e820bdc2ce90c1002646fc7c443bd877a127a7ead21b00593dee0f880ab22e93dc630886131549028e0c180a2933b56b413b85d507ae3dc40f181e706b61da4965899c9eef4e440164f719ee2110a27dd369030e13ea14bc297044d3dc61eb89489ecf004c9634df39f7a0b948334dab80ba0f6c9ef45a7802a4c242d34cf39e560b4c7804ce1895a27ea64ec73318ed0d664de835897bb1bac378887296db051415681b096d70aaca5849718e1e47f22c0c1fd0b0125be5b6836119e51d6e4b8896f0a3214946d443638eb60d8a231c463113d2c4e7b89070936b15643b485fe92f32b6474d859b2af6531421849458092427c403811f06a903fe84f80ff17b913ee8cc93690aee13ea484c06f155924060f181dd036d0d46186830f06a24ca40f546e58e6e1b94352438d8d0a0e321b1cb8706c62daa45bcf672036102448082d32051213e309884e8eb70dbc1b08ce0803b0074589464f936a1cd439d8daa8b0703a43ad445f9fee08cc78b43999be644ba101c12511850376101843e805b00b435880dc85a347049b240dd805a166c06e8908828f1bdc97940dd805a00541c092f30dd619ac3928608805b00b4168900f1d1e17f4377948b0a9d00b614f802d08660054811900e805b3f5400a900f0b761824318827701ba463416885350dde1b4c0ca86ab07b21acc7bb918f0d420f3480c84ff11ea09ec12f85e50a9e182c4a28f7f086a0dfc2c1864f0922455c22f81e1036e0534016814720163dec1cc8a531a7e4ddc6a04399916e25e20a3c3991ef6120c64e88cf26560b2c3f8900d207e3dac3b681469ef7406c80082cf01193276241897992f20b2c8378f6692f340fc2048f6a920341bc7bd40dda01e16ec1688f772032005413b85430a7617ec377860926c203742a748b78af2163c8e540dd8b2a00542f28945084e10d406e82bd12f2052c98c900b193a1304480464f802a09dc2fe86ef0a6a1fec8c6842f073a160c45b864ea04f16547f041b1836206ac0f54f7786723dda811c5950e5a16ec7ea894512953dde16890232a4903460688f7721c9408e00a85fd0bf61bbc37a8697290a0fe2810c2df05c23f2a47ec01111f9407e0688f77252d407619d85c6811b023478050198676403e1688595235e52147ea90078b561fea7acc46f09063cdc11990068b2308cc77c43998b22400491a8399042e1e8c3a58f59222a08cc79745918b224b4c10b500585ee24bc44f4f5989063d6420490049f131c948d749c193822af211fd00f1f1208fa807d019201d406e81382d320cd390e325928486a307ac1a882c291ab390c89d42d1a79e0b422c1c2bd11aa0afc092842f1065084e2c18212994b326c2828c928a03140428b8ca49f1311f423f8f8892f311d43c785bb12f12b9e573806f1495406623e847f20cd40568728d7ca0270f544494fc7a6c252f47e34213842642342379098a01f41d424190629f8f0d5c1aa8649287537de0c384f6887b37dc21e42d187023f1c19d82d0a0033cac119900085a30054a9285fd0dfa1c8435f82d10d8616b473845b7801e006ca6f44a7a83208a44c885b30b6e07840f18f4b094d3dde7bb94bc9f8f3f1c19e82a51a5235f47ec8440a017316464a8c1b192e28e410d873b25dd3f1e1c082a5002a1aac7e386fd1fdb136c2214f77a6c244ba11fcf77047d2d361148991169a15427f5c0ab01ed3f7e39980d918ed) (q (ReplayFast.packedGroup 6 0x1d0c4978a9326c62a6c959947d0d221c8c03e8a8d2a5a4cbc1f483a30c0e42042f48a9680fb0f34a3d947d00fa079c216953080fb51f41e6947b0d2224ac3a181ff125e18749b18a9b152e17a421b89eb0c0a1c8c54783971b8610c41e1807d0e5a4b34a71472d802251f41e6892b03fe1c8ca3d8743125e370c8728a8f11a24accaca8dfd008a2db48589031150a0b2c81c407d872e0f3403e83a500e63ca230ec723013610946e1849e8833182c1fc440394da106420144b181b2184c30e441988322d0c2578b4088331064482872d16921d0c3488b4709622cec21c8433140e2cfc06d83f909b62d2c3998b3d138717a47968c2092bb0ce4749482181060d4a396cb47099e2cec21c8a0708660edc59f441994da106459d84b1898a2d0220cc419168d129e2f4862b10d61ddc610441994da100c20c8433167d106653684030872281c03781f50c16036c89b876f0eee203c43584210c52501c1ef80cd167a101c7214403968a13045a044018bd21ccc31594d50831060e2eb8acc81c7004c100882117b10386070810d0d0e56da051c10d0026005420180e1054a0e04151820101c602ec0c181bd03d612c405143bd9e8a31b2180c353139e08cc136826f1ead028e0b380bb067a0ba42e38439086a0c046f4849d1eea138c27280a329260fe2180c439077a37a48d7940904ae1002071c013002a100c070838105460804180872d029a0cd425380e30b8d100e1008402904342a40a5472d8026080419d814d08070404201469d802608045ec44b186760532026d3630295004e0248011001e004c02683d9096112de396895c89630a8c15284b12066409c4ef44b187020f1c2158f02809b004c007804d07b20f221fec4b7087241aa095c3d90b8d013600983d90b8e011402482a300260a94026800f06760ce41fe83b5038204aa1fec3390676011402482a300260a940268011001e08040f081e70d3a04aea0c905d0d62409c8288437104235945e78eb907aa0d4a009c2a500920a8c0098011001e080409581e103ce0ff4258833b06721a740b484292b221a444e181e5029611a4646892a9387277c32d81e52b5e53a46a69456896304ac2e383fd80920a9415180110872396c1fe940904b210064ef8c0087fb0a940248045009a396c00782a3243a10e421a81e703c20e04008820106760ce42dd85bd20be1aac34e8e6913be0ff45dd840117bd0ff61fe840117c6130454543fd977e1304542412b8256012421a84370022171c15282a32a62196c743825913be12c2095c2a5008a0124151804d0022003c09585c7243a196c0f2833b06721ac4a9882590cfe0ff474383ff177a270c5e7c401179d0ff61528e8713bd04ae15280490546004421c8e5b02560ce4935940904b2277c835412b854a396c100810103d610e4024804d00224184a98899f094a128419e85c126660ff40a2812aa0c30a9472d843900920a8c008906113be417c6be5061854a1e7a82fc2590bc233ca82ec3d926ad2ec64588cf897572ec45d5505b8c860a2a29ec9690a79416626d89529477153451d4f879f0e1b6c7b9505780764e6c8ea505584be041a829c083020d41462d683d92a31413e0939500925f14cc95645f78dbe17da48cc10b08850b5648c892e85670b54159504d99d63f54743504ba6c6110a824c0231fa9411e18982289f27033447fc8ff08853a5e7c98e971f0d068e0f880ab034540de2048ffea067178412c48cda15e46244665031a8623c82095c5430256278a815cd43099e2bda1dfc0af02663cfa071c3bf01c5406e36c8d18a01f5424a124fdb86161a327ebce1f119a387c33042c3861a0b0c0f54bbd976a2a1425c8bbc98cf10e499e40e3855a038a454c71f11520fe21b1c36318cd3e160cd8f849d1f0d4c0b689728ae7171c32d85730b2a53a474784750ff53f3e64b8c9b0bd231f27bad1a510661d926f4d27f1bd115ee150857a8e1b1c343524f278d8a1cfc37d4e979f263dd234ec69d2826192c2be825906b53a0e3d286ed0a99372e04e81ea9b8f11c47934cf38b7653742a749c3938633ca200c401139e0b2c74b440184660d4e6e58e82813f027c2009328813b027499485e106a515ee6e3827c85eb119c17a45738af615cc2e14c13a8be304c5e2497d8b26454a4b5c20700ce00aa1d3c59f074d13cea32948a880313cc20040278a32009a092c09d024a0d344b542c3813a0d344be82c29f13190c0944f77824a3dda769c2cb05c23c12679ccf3079e3b4a7bbc68d106624d27b6c21b09b9369e2758da69e9f273c1708390939f273ca014f2f8d0a1b92300c7210e321802792cd511c0e34da781c54f0b8d3b4e78182d31e5d37660f581251bb10b0634694690581340e0f78d029d8b445c187959e87fb13bc1fe4e839e523c94721c40f1da104f6935813c9acb3e3c80d4ceb8046396a34dc0230c09187e34d861e9633325c1db8c86962315142a4854b1ac9252e00b84750c3d19a6334878e91b31cc4370467799d612bc56d460993ba4b3c578431584ba371c04c8b188047008c1ef802c8047008c00e894d2a49008e01180150b761d1433b87450706076c0ec80232a7a0a7c2dd859504ee005417c82f311b2048490e83930c12531418a8fce8cef1a9c58846098bf653944a540238046182433b894d8dd61bc47c44609804600543a28ec50bf6) (ReplayFast.packedGroup 6 0x2747b5828d201a099413f85870b8615c43d988711bba40fa2b8c3cd013a3dac3f78ddd207e12de9e683e3a18640ea0f4c595096e46ba02ac05503d23c1202ac0551ed602cc146900d00b6181c02190a7208a43d413283cd07c640ec2b8923480ab4094059828d201a09fc3eb8f0500b6011c81d8607208a1c5c40f805521ea1ecc1e6951c8c0f467c2d786068faf01ac083409d81660a34806827f00aa21fc163809c8ecf008c0414717808601147b58faf05b221fa059c5af045202cc19a82f2816702cc7b58717208a4874031801b0b5e08a43b383470b8e502481d83cd0fca403413288db0f2e0c6489247979f5e4c6424288928ecf0ce473e47178b5e08a413d8607a35e1e5c0b140b3a43a018c00792211e0a16bc11480b3013a015482291af0b2a39f472d90c1005902ce90e80630b5e08a40599045235e0cdc73e40b3858e506481e92211e0a16bc88687a90fde07a48598347266e40ea04ec0b3013a07a611b902481671f5c822827100660a3438b900d0f6602243b587ef016601cc995903b01c30f7c364409d81c21f5c05280b10fae4114138921d00be16bc11490470bea0ce41bf83811022027439585c7068e40ec1e68661224a4c6491a40e18bea1f5c82282710b1a081c01981e905424874a0c903d07a603840458089207e394480640e18036006400780f31962038481d41e981e617d4138858d014a1fec0f480b30ece433c38b921d00be0804303931903d606ac009471784fe0a3438b47fb8116022481f891f20191f5e2d785950b8608dc81283df0e5b00b472d4717903e4032303cf6b205e09cc02a90430dbe06843038403201a07f446645fb80aa10447b58db7208515ee271934a8ae3101c8808097207d141e7a180210ec9118623090af063d0f2e25180150e2e387a0c0d36313c5053e0a7827b029e060406183cb26c6141c48582ef223906060a780c307964d8c0c08507802a1a9c39e84430882136c1d783f88303053c06283cb0b2e02fc00a94090b8e52142e08507206a0f940c087d68ad71c6c99f43cb879611d40b8912726c60f643a086fb0e4239c223ac01520b10f2e0a79363123107ee1498950829f053c2ca8597079607ec2e38475224e09f4150856f0ada4d8c1ec856b04ba23f49998e708ad7449c9b186c50df61c6c7384475829e16542cb885103f604ac2b843cb829e15b42ca83cb03f6165c893827d269621449b18901025625221e5d3fd13ce15ea0fdc14f0b2a15b42b589af0d8a07ec1e5857b27f90f2e0a785bd209507ee0a785950795053e23a814f03f617042d694850ae3447413e940926c61cb4893934b088210c42b490b4829f07ec2e085ad0b5605c49b1814f1ce111d69a9802d223907ee00a81fb0bf611d49a9802d0e7a1ad439e80150bf907ee0fd83cb84fa447414f953d0d6223f44a985690d8209720fdd363037e15c40fd810d10420f2c343c6b122390f2e00a87fa83f715c439e81bf26a600540fd85fb005a0a041e541fba6a6013c2b8873d1c3e240400a827d107207ec9fe89e7235a41fc2bd868713263b8a41cc571223a00549b186b10ff73fb44a94571837e387c4808e5f26a600549b185c1236252142d585ad0ff609f4945934b009e10c4034857127fa1102410c0230ae51e8637986ed0cde1c942e045078de61bb431f85068e5b242c17781bf0de61bb44dc4463a8ae118a366d0211be506060f181810d0d1b262cc88ea8d1b07246a08d311a860edc529467590720e8230ec4390045047608e89408c0f4b1442e8dd489c314d436187410df910664518bde88033fec1698fe6874718443098c3e8027004c26b4317862e080a1a8c71d278d0bfe1a8868c821f15bc2b593ae81bb1bdc33a40c7820622aa03ec07d263e043c1e6947b12561d0ca3e80dd0ab60bfc9a983a32a62079406343a38d221d0c1e680dd0ab61c8c0f08923093e058421f83a303ca11a21d1c55b124e138c302810d286a0d4c1e983d520ee103c7be42ffa8fa0f34a3d892b021e1d0c06e855b0d220bfc0f383f907860e8c24f43c389ca370a1d1c16520b90bfea3e83cd28f624ac087874301ba156ca989489076a2494348952d093654ac5d2410f80fa100c1e6892b086e0e8c26289eb021e2a6c05581f105fe2a5a087c07d079a24ac21b80cd0786043c20043c3879a51eca3e892b0e8610dc03e80cd021e1a441e143a380fa0f34a3d892b28fa10dc06684030e861a445478a1903de01c41d1840107870fe434886c30d7e1b04a2b84250785100630c8427078726ec96688208747100c21b8a1917f602ac5fb82ff8bd2498203ec3cd28f624ac3a1947d0d224d8c0ff892f00fa13145fd82ff074610dc30e8bf70c0a28642f481f500e228641e692cd01064984052835287471c8c3a1892f03fe4d8c34883cd074645e4a3a87631b86528ca2b43a38d221d0c49783cd2a5a24c436486cd28ae16b414542ff898a2fec17f8be917e613845fb42ff97f61d0c348843717ee28642f4873303ea01c41fc860b0c4218ac5d6886b01b2442203ec3cd125651ec3a1892f25664d8ca3e8691151e2a6c54983970d7201f41e18437152e18144f585e90e6610641fc8a930a8e1884215862b1506515c24f926b10c20df4977856f0c9a2a1c3d083a305fe40e21e1ca9309fe2a341f483f90c16100454b407d951e0e5c1e6892b28f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce47bb810b054a230412b82590ad206443fd8581088a1e5c0099319176a31d463c8c710a262d5a180c0e50b8d08b6191810681cb0cec5b040e3886e0a9449585c7021a0a9408380e501c6042c151833913be08b42f183010cb6525c1d240e381ca10dc160901d01c60ef2160c10d054a041a072c2a51d0d038e15282a3086e3af4080810b0402277c16082a50546178c1c081010216080417f80e51282004c07188fd035610a2160c9df0e46524c30c93f505860794160494187020404100842b05fe4c6449cc6b10b8d1c3619d820d18d11c16382870c926b215444c48318b1a208c40d87ab10de20c410b4931823a51da418c5ef29d505262ac86f30a85047e02481b50292047608f811d26111ece2ee87b286931454707430f8e7e20c215dc727061d091e1ed824680bf017c1a4418983120aea491c1f31a0523de0d788f6922f165c7f4468b8d16463a489cec112f1094600a825091b707647a54359802a0d62280c501194921a600a896c8c3b18743024337866e3a4a418c6c32975108606d817b07d2068c3c5880f10621084387886891831654a77419f833e26247b7819b1f6d141628287d5854a008a3bcc02d0c0914167438779148e17946808fd50faa09ec27f917319fe23045b7911d120634142828cfc918345cc67f851919f11f568b98cff0e7607e48b4884710ce4adc14f8c2c8ef30a942e4c6051cb653ea2b7c22909b9074e39981d28adb03ec3bc87d4896f2fa42f58d608543172421e4127a5ae138c2be809b08d24f8c09340eb91ea3b9c11982371f3e03ac7dd4247884a4fea0f4c27b11b50746021953482c7010c98240eb83d216bc90e822900320c2c02a81631fba03ac0e889231f4d058e2d782290616015490e80191f8207441508163068215b412e8fa683d3074419f828d052a3e9c498892300a907461238fdd0b2a12dc14a81e903a112de8ac85af067208a2123c5af11ea3b9c2f28247283248741148fcd00320c2c0b182a10ada166412e8fcb1f4e0f4413284b70b8e42cc98c8c64896f23d4773891726324cb2150c5af118208a20b1c5af04520c2ca0c82a10e4612dc0b185c0896f1c8c7e6859902c63f2c2f2893911ea3b9c01984b68543179449c88f51dce00cc2d78229061650647e6904703d216647e582a1096f171c48987f10f563f041378a1526590a8647a8ee71f9a16647e583d10ade16f4359854f222e1b142319338848f179447a8ee704fe0a3414a81d11f4e173c019893904ca091c86787a3042e0b1c0f4810f263107a62d782070b82170c4de854e83a30a347d3829504fe24c402a8935051a3e9c7a482950b5e09fc0e88fc1054207a49618fdc85430a342d782a1096e09f249ac8f51dce00cc7e082f7263209845d9827b1fba24e42e7821722c2091a498c30b26ba4fcc00d88c30d6646c2491c3411f81245e7ee893900661ea43f783df12270f347e593cd073e4cdc7e9889f08d63d24482cefb25ad24062a7810691e3010c4a148db8c0a042c5db9363088633ac88e459d8b3a4b42468d461268610c4390958c919b1654a5585bf200e3a6a462d4b925ba015c02c894e91574b6c02f8063129d228e8b984428dff39142184665a90219942df43338b9e1b7c87d432b8656336c59b432b86660cac56a4303a4b21bfc181485d82464afa285c8c50a16303241cd3631b65207e01d8cac9023166c5ee409d8b1602723fdc0190b024d5c24f429b81320a6c819854e8c47264c311842b0f670a442d445918b223f8a3d8cf851f911e5e0518fd685ff1c7c17f476b8ed609c41378f508ed73fe41368f5686b709b41659234862f07ac1ad831707f11c5e66a831d19e1074e30985eb03a51b2635085c68b03259c47845518e421c6c2a8904680d324042c08e1f00d10c3e38d830f1269181e11990088bf70fa4908913f1c0d17de3a2833928b515c6011866f08e9154e2628b6e87e719bc1f1c73d1ba102de88687a90ed61e8c3f980390b9a022c1f99111016e13649c343478b0a127a129c0210022094c0674249891e244a0fdc5d50a99015602a8fef04660d1a059d3191125027620885f6810f019c828405b80b643aa02ac0b30b5e015415084b7208a16342a98f05006602747b58571010e1b2481d81fb00920f54995839f0bf611bc48b90cd208107ee0188fae810f15c402a85af01660a8425b90450aa63c1404e8f6b0b1a0f34043887707c5021e02a85af01660a8425b90450aa63c14019858d04be021c86787a3042e0b1c98c85fb257640ea043c3cd00aa16bc05982a1096e41142a98f05013a3dac146900d0b9e097c13f8871049240fc04381fb0f2e0f8a2b8c0550b5e02cc15084b7208a154c782809d1ed600cc146900d0b9e163412f827f0fce1fc486787ab10e2092410b903f010e4c640fdc0490fb606bc0d481fa8aa702cc02a82a1280d12de01194e680ab01541a3c8f51e090156059828d201a081c14a85af00aa07a482282650bea0a4c04e8f6b096e0d1c2e3903b079a042c30380930aa61e5a25bc20701660a542d7805503d2411404e8f6b051a4034132827f0ae23bec32d903f079a21c43d987ef096d15c6059829300aa17d410382950b5e07a482286070d661aac146900d04ca09fc2b8859920760f5404f903f10e21ec49e6460786fe07aa2b8c05501660a542a786b30d56081c2d781e9208a) (ReplayFast.packedGroup 6 0xc36186830b288a1caa15dc2e902420aec4b18ec91d8a22a21a6c2e902420aec1bf856f061a16741c0858102e250249cb834f069a0fe40f5842f0b5116761619409238d0a6e174829b0d3a0a9a2c0c24d05223b222b7c1710cfd14fe0fb81f503de295c9b18a0a8a7b04cc114453b8cd619cc1454513832a052c28394670cf203aa283c1950a0e2bdc4c58ab88a0f04cc09a8c7c89e710449c644dd89061214075442984e645921d1c6f70b2e0e8a1dfc2cb263908a605993531f7902ce05988f51dbd02ce035839500260efc7df822907aa137421482a71f460dfc1c08265194216bc02f8295226a169405988930e3e0b1c7ed44dd84521f5a214c22900d6004c153828d194108a603583d5046e32847d885af04be44d4059830b053e08a2059c3950b4a02ca20ccf7f084e14c421d43fd821a1d9a1dfc8f50b3a0ef40168fb1046e3b7a1dec8f50b3a1cb408343a385025494a6281fa8733004c153437592b21064201431194ca29842f48a5285cf1444173430186fa213a17dc5d705010ace09e8398855709bc1308fa4851329c40378a0884b30dfc46e40898112207a125d54900e601d44fa42018db609a410042439cda461a100c34106ea0aca0c8c1571f55056e0ad889e831b138c7bf8506828304348788c9e82031b6c2c485cf1baa215c86787c30c72092a071c37d0f3644aa051c311132101a6a2687ba80270a942e480e307be0b0403483810026028c071843502020a8c1528201031a0cf47bb86b1085211d46408c7b182e315c39d8e1d10d901a6085810101460b041c0869d01c610d421c810d05460a9410083d9009e06348c780690281063605182a501c60f64085810107021a7421a84390546080419c926b2812090c2d482ff263219e44dc83fd031a275c4ef4141802a0cf47bb86ab0d6216f42dd931908ea0504679853d13be3a3c54241418b0e20d429f4013854a0434083810b0202028c34e80e308720a8c152820100262ab461b8c1d175e05041df8b5302160404051869d05460a941008fd71cb6277a0a0c36b06be2d4c8e88c2a8027028c071843508720a940098c8b041a2faa009c10b0202028c1c0869d01c610d421c82a3054a08040a0821b0322004c14483390d623ddc98c8c5c802708046a78259002654448e88cee85130a248f1914510c2381c46b428984761d7c4ef41918282086406f86170146038c21c82a3054a302454a8bd50672302ca8f886b10c2205c8a284bb245a0a245fe83ad0476407a0a0c6170646028c07184390202042c15182a523e605043dd91450f96218412c8e0705562efc5f18c0b152a0fa419c8c0303222f245b58bcc85570a94085810101c610e405182591c0e0a8c9e882fb0746235c19c853b06020aac3978d5307d2368a180c8c106010aae07184390e1a0a8c1008381014610d408083391eee0a9415586b10e010e8e085810101461a74071843508720a8c10091d1037e13fc1d189c71e490e8e08082a50546042c051869d04023f5c19c89df060339042b742fb82160404051869d04020bec0c381b685f70e04051810b05460a9410088d706720bec46086050326137217dc0e308720a8c15280a3067206443868201070210d40808f7705561ac432242aba526335c655896f055640b212cc2011812353c1f48d9f0026061c34e81b68027329c1008ba3002626641b580af1e7d028e071843508720a8c05182fb04b235b46268b2d05820cd45d48cd284b30434152825901461cdc17d830101c610d421c82a307462bf45848aad15d217b4a9043a385f6028c350830101c610d421c82a307460ef42f68c37074a3c921dec0a30546038c21c843506020bec1d1862910c2095c2638c44874732fc6618c270c22381c06f886b10c2205c8a292510512334411d823d26c232d217dc0a3099a2234051c30101c610d421c82a30402028c0728b0115622c345978b330bda037c39d8c7715a60c7419a919515be222459b40a38602038c21a843902160a8c05182fb063a0cd4a7d84f30a26193c0fb85810aae2104423914510ce0e8c6288d731a4233d21d1c3a3077a4f446ab45139b4a313c6d488890e2d13ce19a8b608147038c21a843905460a9405184f3252603946d28c4f19aa35bc6d480df193913ce051830101c610d421c82a304024deca7d8d511b4a313c66a8d6f064617b40aa821b01be47cc63b87bb0e0e5132051c0e30872042c27985130b0253ec27f80e30872028c8d48d430a3a2e6a051c0e30872042c0df80a31af9160627f875b12060d261a488bc8a2754f44578dc089e70c040718435054603940fb84f3077a314466c8d7302aa0ca410d91f30f761efc3e5884906121c1c2ab44f39aaa30ec69c8cc122d2037c909912a877b17b41d191fc874b095c430430181c610e415280e51801096619a810684af45143e490c881c70c042e38b61054608042e3874501c60ce4152865b09e61aac1d2825704b2064401087650ff50e9608581010b8e1d1434e82a30402038c19c8f77127210a48c782a5074a04341de85130bb208cc26e451388062eac76b8a84877b042c080869d01c60a8c2798f030cb6079447681bf087614cc9b186d0874b24e415182010b8e1d14071810106723ddc08582a5231e0e941de84298d3a4c621decbb5182a3db462a43a58b8e1aac32d8939054608043a280e30202)) (q (ReplayFast.packedGroup 6 0x37d441387f32af113562a58545087210d42418d5c85bb0224891808705ae099c2c7808b079a062c01d8e7705ba15e43f887ab02b10b7604382d70906099a16bc3df0115099e04583cd0112152c2a4859507ca0f646e28e8500a60ecc3fb880326a2448c09dce332af23a22078c10d1b59022e045921b0112138404385950ae603c42c7848304ee37ec20289210a8e15143f387ed0fe620ecabc813b0a5103c62a385451bda3a44206847f2ac6201441d852b034239ca045c08b24360b5c04484e1010e15246fa8e891c2603c475582dd1d3a165430283dd119a51fc46086ef0dea37342a78e771c6e21341ea826717a5017602e919085bb0b5c043808909c237d490d8e890116384c0788eab007616541e791eb0c0a233475488bb28fe1bbc37a854f109a4662078c5470a8a03c420984890fce1fb43a5881b107655c42958ea9032a409c74e86d12b1e3732045d21b05ae022427080870a921514243808b1bea16544dd935128fe17547568de30a9e1a84abc8de7100a05bc41584d48277378c36993928117121c0458595137651fc2ea8ead0a9e1a8473082dd027639da045c08b0b1e09da045c08b0b2a152c2a38605137651fc36985cb0baa3ab41fa86a10a9e201472c885505ba197a397d57110461c363d581591ce50b5e044912284ef1024ab187ff271d02261528821011104ee2a48545033605bc26a882f0275022601184e1010e0b5c90d8277011237b401c872e8113097c13b802d0e1a12240448743034237d417095528e1b37ec75584090e190b5e011825f09c2021c90d843f005a10943ad82d71d223a8424187508eb711fc016827704be02243a181a11bda37c41708751879e224a3a1ce731bd639542098eea81131d0c7398deb1c62163c20980888e87151c2a286dd0a5a20f43d582e102b24cb46f6472b8f5620f2386c0390e5e1cac7558e390e1a39ea397ce331d1239cc386c70d107d1cae07884890fce4e343f982e12ac639da270c27b09c11c7e3a1884c89c3042c27047178a8e151441c44e189c202942f28bb70c0a1c1e38a8547038e0754385854526c6507c6cf917514d5138696f860509c20332043c0871d861c1c38b85e31c051c5e0438ec30b2a1cac758871f1bb6021c761872f0e2e4482397c707010e486c761472daac2045c3a8472b8e0e021c761872b24363a62395c71f1bb61c1c0438ec30812558c400874f0da2409c753471fa3ea1c1e3838eb1010e3b0c1f283df2246376c38bc02d046e39ba383c0871d861c1c74c83e507b216546ed8ea70da21fdc40194ef2af238fa383c7071c06021c6548ec28e1b43bcabc4707879a1c1c1ef8e988e0f164c0c545d1807606662c59334810f1c1c9a98e990ba2380c20a80871d4e0f440cc86d0810f174470193531d321c1c2c6870d031608cc75880871c591c36383935307aa3a622e8d3531d321c1c1ea93531d3217443d1810b0fe60fb475887a90fde4cac70d84111d7e049c40a889e8da3152c2a4805307a20eca1f6c40707d917469a98e990e0e151c08586d1265a08cc11b82c71c5a39bc4738e3f1d020f547ad82cb0ba203ac02a8eb10fb60c2c15e470791ea376a368c26f1d011a7621a80228c9f4c8c066892f0ec901a6034888a845b0a9411646179c3a2f0464085ef195d179e4d085d3002e53122f1c10b04f63e4a2b8c2751ca606da1e5cd5f24a2360a0d1c391081e1054238907c82eb004c15385e30bce05d49bd8205188a004c5538571079505d60ba81a3154d179e2f1874502ea0c8c9e38c4b06462a9c2f18b511d460ca460d8c25063a30a48b98c45117e0fbe15488b283470cbc60d41758346311455381750797132c6174175986a0f2c5a88c47034631142f1874503fa004c0ba8c4b07de310c2818aa7223a0ce46128155145201bc34a91811f0612d406d80a5025e310461e8e1f2b3505d60d18c45002628a455381f50bc61cd428d8557108a211c3c2877500de42f425a913701f602946208c3d039e566c0ba812f1c3d0f2e0098a290346311455383cb00de3faa1e5caa7002628a428e81f50eea211c8b48c4683472a9c2f18013145208140d183cb18964dec9b18c1b16a230d409993cf124e13fc2108c4287970f2c0d144df875a054ca9843cb802628a406d8aa7186a311c39989c2834730f461a8013145210cc6178aa700e2311c0d18c4b079612e462041a3a79e13fc1028aa70bc6004c514937b26c6249c60d8b51188604cc7f5817b0ee245040d143cb802628a455380710bd20f2c5a884458f223faa1e5c5e9279e13fc1228c430d72179c3f185e30d22004c5148aa700e207d43c48777061a03dc0e581cf015a137c0ba8bad088a04bc1e545e3988e2a9c2f188a51889178e2f18617086630f230bc01314520edc62445e3989230bc2678aa688bb00049ab418f805611740c745d9992e4e8c6c645c98bd647f20b0c6910c42455c1dd8e4702c2204cac845a9879a171a2ceca8b17ce258450b44ab91de12ac26284b91af112ae2558b1c8b0306a46b881af000115be9859592841308244d3442f90661d8a1a7c36104510d360988b1914710c360fa923a859b04a48db42bb859a0b3c075429b915a531a09ec34d057604f41a68291053504f61bf834d05760ba43d985dd0d6616049a7842f027a0c346ec82e925d224ea15dc6b305d2153c76486c50575) (ReplayFast.packedGroup 6 0x22474a807f1d22092474486d901e2151c2a281b30a5a06543ed80cd1c1a04fc12f820110e906ce04380891d2a03f441e87ab22cd04fe043874b01123a5403f8e9104923a2436c80fd0a96151c2a28e0d027e3a142128d5d1ab60c3c6b0413f8a96152402983b90aca0b9424640fd81e2005403f805d0112021c2a38545027e37b474a8e911b8a1b640d982491d1223c42d3825f032a03f42968e0d040220f2124c40b2abd03f62a38545032a06a40d7852d0b4620dc3f9881b027655c407e8e8c836704fc03f86031d2104fe0438483027d015e02c805711ed04fe09f80f1002a01fc044808703663aec6e982491c2e010413b8eab012e1f6c0d481af0e0239ec19386db05c2050c64d4249811201fc75d80f1010e00fc13b8eab012e23c464f825f1d420f9402d8e290ea21ff4100c7ab109506ce04481b311ea375a0d9c0870082020209fc08700fe01746fd848900820312078c13f02160174078413f80fe017409f81b28103163c040413f806a021c241813e8367042c6f6413f82160316043858f00ba02246ff8dfb0103104433a956c80ff021c2a2808104920314706848700fe04146e2816d162a152c21b8b0480ff01fc04080cd04be4b6c0438249018a383424380891d2a152c2a385490a8a0b9442587a30f521fcc3bf882d0276531c6e2816d113a134c00583d31d0a414474485cd07e904ee04b80950275031606293e501010316043808904923a542c480811d1a11c4ab8881b10de03147068e730db653ac1638db6818b021c12484711d1a55c440d886f01123a5487c8e7280ff092404380891d2a16240408547036a383473984870db60b8c0628e8d00fe11ea062c249010e020473981b51c1a022474a82e3032a121c270813f1c66080472480c5017e030c00a81ad0366049c0968e89005655e4455800110023884742874f0ea104fe17186db0a96151c01e911314f21e8c3d487a71d1a1fcc3bf88550af604fc44c8e8900164d1a270c0870112092474a80811ce61b6c0da8e0d090e1384134857d1c651386270936317f515f6040810b010e02241248e951ce61b6c0da8e0d032a02541d5826f14f2138474685590c9d13862a38545180614d460644299b62386470986d1080e000a124c4290102021c24184e1021215f41248049036a4f946db82c70baa482c12f85f3112517566e68ea9006a1752124c57d010e15e41248dcd05ba384a2bcc035007e36c2124c109010e120c2a485450be647ac2bc87ed10561344351824905ba38544828e04849309246d845f3879a0f541e78dc9084a16b46d383c489c310a4040857d09c2373440a8db104920f341e78dc90b9710948288da70876156c0004249810e120c01f85490a8a09248f587ed1b9e20ac96b84d10d463bec6df44e1810e00d49f683d505ba1f9c8f5874b0da213842e58e13262e38522e5c8152b1515f60438483011215f401a83d505ba09dc8f595728afb021c24180891bae010413b44e19d3a205470844d5820a2312214c081081f04141f288c4810301740438ded0102377c16e88f51b590b7624785490a8a4fb40b683d50fd109de1f687ff2879020602e80891bfe0b746fc80811bea173420383ed0fe6215c13b42dd808201740448dff010e11dcab5957110620b846f5408180ba37ac2a3854509c615ec04093251efe378c7e38de50ec60d042ac8cec84ef01740448dff010e4c4c6f5405d810e0b7427085890852103c01d84152ad609dc02e85391d5105662a5854719fa34d41e784251d3d0176214840f010e13842c4841504ee0b742be81590b96384c67c858904ee0f541e78dcd00ba3a720acc03b0b1210541d087ed107613543f887ab02b239ea2bec08709c210a42be840e8b97151c2e5457d8076162420a83a10afa1fc22e5c4e31a7915f63d5935a881f172c20745398a96152469d8cf91a621094ac8902a881f103c744842909c20b740438539082e3a442be8e8d09c617cca5e8e488be7021c16e84e10852103c74485390afa3a3420b8e910af638cc3318e728afb00e4ab8883105c239ca29cc5390e5e3a3229cc5391d2255b4386883c8a731c542a381c703aa1c2c2a284e304ce352467e843714aa48e46a5440f8852021c270854b07e220143f98857105620243d5876d081e17342c48715038e075438585490a8a09c41c5910d218e17cc32a923909a110a616e80870c0610a4241957d2a2e3a42214c4e105ba0224043875f09061e24a8b812308523a2427193251dd23dfc2be864924a64fac2ac88fd1a52255429c44298a96173420783f10fe6215c2148e728f13120c2438767a6a638323afd2cd090611c62388e8c8eb715242a28d468ea3152c2a4943e8e87103c20a8e888c0711fc04344e18112138474a85cb85ba4b32270c2dd0112021c2c7803b090609dc75785cb09c23a922eac3d523d5172e044808709060f3c2bc87e70e961b442b9d1f51bad13862a58e2b084a375c1ea8d0689ab105cab642dd85ba022426a83df1d29135616e808707be0f641e6854b0a923a141f28dc500a60ecc3fe87ab005e444c73942dd810e120c1ec803b079a022404385790fce1d2c16b84151d4a0f943688dd685af151413384331a7d099e2a58d308117120c0434089810e1384044808b05ae099c16e83cd09aa33ac6f385490a8a165446086031bc6120c35185d709a2))) (q (q (ReplayFast.packedGroup 6 0x1d3c3a88e850b5a16fc311803904910226748805d079a1c540e381d50e16005473981a101123a5420b832704e61b7c41e883b0eda216c05a92390ac102262cb85d701124b2435685fc849338cc9d28e72836700dc1e6805d03663a542cd86f7298a05f20d9c037007e06cc1248dc5079a43ca124c3cd061e369c997843b0ab615641e98725078a3a120d9c037007e06cc124830f9d121d0c1c54249884a3a141e9810d1b8906ce01b83cd088600fc0d9830f049239ca1c5c54b07e21fcc42b88090eda1c540e381d50e161634138838b2472442a187c5310ab2017421384e9147509262a58e8907e220243d5874304e600e42c6821707c20dbc86341b3807e00dc2a3816f0e86109474283d3061d05be69e84c515f500de02e83b902de11fc21a848d019200dc74a40c98dee1a6a01bc03f077206cc706816f049211c423d847f086a123401b83bb00ba1d0c7258691007e0ee40d98e0d02de0924238847b08fe10d424680370a8e15140648d811b0e14d47a640c9807e0ee40d98e0d02de0924238847b08fe10d42468037002a0eec2a38545019213866d084c7164900de0ca80370a8e15146a48d4f0a6a354c34d8d3f1d2a11cc2f58e8d07c2138c744448d877209240b7803f036606fc238447f88f6110401f81b3077205bc12484710a8e151423d854b1ace061c9fe447b807e06cc1dc816f049211c42a5854708664d8c30e8e95037235a469a85e91ad511c6706854b08f610cc21c847f08e22dea23fc54b0a8e11c45068b8d172202b420180231d2a105c2f48e910a622e4a23dc54b0a8a11ec2388b8e88f7151423d8471170111ee21a801500ba151c2a28471174228445d180ad08061a7474a84170e8617a4748842707ee13a45d386f307f225fc739933305be2d72124c16f007e15242a2824908b22e7c58884351a8e02ac53344598a96152421c8433171634cc0558a5a849305bc1dc854b0a8e15241248459086614cc6b144598a8e15242a28d93162214d421a8d471b321a6cac28d9484930ee40d984591d2105be0d9803f0a96151c2a4854502de346c68e8d09086e33ec52680ab16ea06e6299818703fe06e20b7c1b30772383401f805d0a96151c2a4854502de11ec748819d16e22de45bb890f16de10dc20684171d123a541fb859b25921bc4361824888f705bc0d983b91c1a00fc2a5847b0ab61564246847f1c1a11c45b7448d886e341c5b8813515c911fe2a58547002a12340558b7116ee11fc5b9448d802a152c2a38a4f1496292423fc47301922494746447b82de15141dc81b31c1a00fc5bc8471833639ca0b7c1b30772383401f854b0a8e1514238816f08f63494686898719fe344c064c05d08e63a3432084e30e863a542cd92eb073a0324a98447b8a96151c2998d0b15d610dc0b6959882df152c2a3816f0ab615642998d0b1a2210ac21684731b863a320b7c05d0a96151c2a28d251a1a261c67f842508560f043a18e9515da34a42cd816f0b0e1aa472c4471877200fc2a585451d2211c423d8d0d084a3a242068cfe88f70ee474881b3007e152c2a381ff0372061c685842519fa1034744447187723a440d9803f00ba152c2a3847126c607fc0dc81e3030e342c67e8913082e3a52238c1b30a8e1514692818703fa06e222cc4ff037d0d1e1a3959126290f86ab190e307c10ee61ef83b887bb3a9475d83db8902021a1dcd59500b90ea62069562874f0f5c1d343a1a17e3a12193c5470a8a068436f852e85bb152c2a48081076637140289370836706cc16e830f91ea371216ec1b300ba08dc1198e592b6a3882124c443087e4d8c213897f16e906ce85f805c807f017401f8ddf036642fc6f641b3836637c402e859707b23f820d9c03f1bbe017412487f710060b7423e846f1bf606cc6fc42dd84921d2c3f383cf1c35092601f8ddf0ea21b446f093731b5906ce32093251bea0fb4abc8dff1bc6166c37b92b481fb18ec08c8458811701742cd92c88113175c4089306807f03f46fd8481007e0f941ec8088807f022c6f6803f01fa37ec2408715038e07543858249021a06cc6f883cf19f2292c20891751a2909260458ded01fa37ec2408dad07aa4ed20d9ce2b1bea09dc1ee8dfe811703f46fd8481011503f607e93531bd903f6242805d011637b401f80fd1b5a06cc6f882491bfe1bdc09fc59b07ca531409f424984ee37d41f285470a8a0f3c6888d1309c613ac4d29338836737b46d583db0a9615140d98dff04ee37d412384250b6a3574100d32f0ab20fe20d9c05d02fb1bdc09fc56f03f64c1a07ec08b1bda03c62a4854507aa05b4062c4d310561fb470d408b80ba56541d483d7011336b40438df080bb4d4c02e40878a9215140b683d30b8a02062a5854902f901fe9f28ea080bb021c03f805d010211fc74840818116017607e80f100fe0224043805d006a031409f8201010209247578405036509260248089010e151c2a289430fb6097c0ca8e7f0dba0b84296872b2659080603f805d01fa00d406280f1027e012404480871d7609dc755894304be39ec17090128367021c2c783a10fda20ec04485470a8a020429486dd1cfd04fe03f805d01fa00d404382dd0112021c70b80811c310176078807f00ba022404385470a8a37b474a8e910db20924744813f0f4620dc29681950fb60334706825f109504fe02e8ded010e) (ReplayFast.packedGroup 6 0x15140038b81082a152c5c78549173e022c008803b072a0e1402e80f3014e110c0a380c90776138c70c8eb51d4a11e4396805307ca375a045c5450116097c0598d3f0a8a001c5c080b5002200dc1ca848a816701740a881830491022e00380370a8a022c059843501ba2e04074cb79072e2e5a06ec08b016610d4008803f0a8a02d406e8afd19fe03a40ce810d00ea36c2074c0b51cf5037601b803f082639ea059c007002200dc01f854b0a8a2e3c69b8b092b02104c09a8e16811702cc003803f0a8a110c06e80230492022c5c040dd943a2f8a059c007007e00dc2a28415170202d4059819d1cf502ce00880b3006d02d6008803f0336068470b408b802200fc70c819d1d75001e00881bf0116017400386f7039a017400380110dee50e422140078116151400380b50362004401b8395007e151420484151d5e386421284e31d4a11e41e78d12816b00dc2a385451a9234941cb8d80800f004401b803f0a8e15140038d49082a38642428d80800f022c21a83cd09fe065402e86510e2a1c442a485450a6a001c0a38d471a9e354c1dd8e0b007e00dc01d854b0a92162c0cc85eb03161f9c82b80b51d39001e29a808b079a13fc0ca8011007e00dc01d854b0a92151421284e301ba162c20a819925261f9c12f874b20ae001c1d98e1107363a7a06ec011006e0e5402e86510e2a1c4438585451c3211e46c3811b1b15022e0088037072a00fc2a585470a8a359c06e8d37082a03a427185351aba022c23c8e1881d3152c2a285471ace061c008898f088103762a2854b002200dc01f8d370812384c2428d5c802300dc01f805d0a96151400880dd01d2102420a81511d5e4c6c37b8e4f0a8637a473b80ed19c623041a08e3681db037400880e902a2017401f80370812105475786f7268a150c18780ed04e6073621a869a81db00542cd80ed15e20f0446840ed8dee166c00a86090c8213941ce854c81d30174193864123320c3c06e80110a96151469b89951a7e03b40749207283e0734320839d0ce6052a0e6c1e30a96151469b843109320eec2788cff0e7a06962618d5081d303742a2830f002203b43848cdf1a7e04bc02e86510e2207340e3870b1aa6069402e83270c8203b406e8545132a152c69b9199061e004490c872303a603a421841d380ba0c9c320919901ba152c2a28d37077606c64588cfe81db03742a289950a9634dc02e83270c8246641f0854301d206c4076849b122503b602e83270c82466406e854b0a8a34dc4ca830f07c2150c6a984ff002206c424d81671c8e10c48588c37073a567c4f18d4f19be19c40e988fd295a2f8a074c1e701da03a42168d712a6219e21f0c327061e139406e8545132a152c69b805d0c82466400886f70de6507c1f083f90d22278a1f0c39d2662052a193c30f01ba0044097805d0a8a1d6c69f832707c21bb427e81e10a8a152c69b83b5094235441dd84c319fd0f86097801101ba0c3c2a28d3f064e152c69b875b0a8623441dd8afd098a33fa193d2270a8a337c02e86510e2207340e3870b09ea37dc6a981a5834a2e02187c327061d0ea63a980fc864f151c2a280dd0a96359c0088435028e3522187c5470a8a03746c0803702df34941cb8d4882a300dc01f840908263aaa06ec01101ba10cc21c8147279e152c2a38d3502a201720a3c037007e0174204841508263abc0648eaa81bb004401b803f00ba0374204841508263abc75586f71cee051c1ea813f1b99051e02e86f700224c6c727859b0a92569c95a8147136a436c71b86910682337206ec0dd0a8e33f402e8c8d064d037606e805d279e0546299832681bb151c0b740118a8e0374008824902a20c3c21983a91a7a0f1657d84c519f90ea60a88c8d02a20174193c32702950c3e0a8830f00ba0c9e1779172861f052c02e815126c64f2c47e83fe836725d4956814a82a3037400882490a9615140a88d3682b311f47334151884e0374008824900ba054495c84ed0a9a278a0a8c42501ba0044124875b0a8e151424f959109421c840f084f909c23602008c05d0bae0a042cd80dd02b219048cc92b909da13bc00a897f084e529ca3f94c50022053c0a8415980ba175c14080dd03660564168c69d03050a062cd86f10bfd056601b805d01ba06cc213815904e6175c2cd808b0dd600544bf42738a9215141878d1c8367175c2cd82d10bfd056602e8037072a10dc0c1802d1145037602e9327064e109c06e843302b20bec0d94159807e00dc20a855900ba14e4237815909d214c451d41b380ba0c9c21380dd0ab218fc2198425264e00dc01f8ea51d6a06cc23783cf058e453473f40dd864e01749938037007e151c2a4854501ba351c6c98d79082a0fdc140827281bb0c9c212842700ba4c9c01b803f1c96564438d872101ba00541d4841513c50ea6213803700ba151c2a28eb50b2e11bc4bf83f71b010c9e02e932707520c9c2fc854b1c96564431e92eb13be09f45f48bef098e2a321d4c3a907b210ea1d4cda70ab6000482841a586d20692193c037007e152c2a385491ac62c446ac8d330a660e5c22c8d08861f15242a28d47072e35e2139c46f1d69092601b803f082a104c75d41b38f4a31ac20c8e82816b001cab44089815629aa01bc089006e01741e69594811300dc1e6803f00ba06cc748859711d638840448e89081a0ea440488010eda)) (q (ReplayFast.packedGroup 6 0xd438380cc806b0ee402e854b0a8e151421a84391ace2c2490c89a280130ee41d6800100ba152c2a280230186030405e869d087200545888b0928da1a644d140058006001475a8035001200de000805d05a24bb201ac5e30001000e1dc80050002000c01a8e8d079e0f9401b841109aa3aca01ac003021a00041f292dd0023043402e83e500223d9c97d401187ca043487880150002010c02e8597075a4404a36892d029e1a4498a4003802201742cb83b9000a000401d80031d1a371432080810fee200c01a8e91024e3a24abc8e3304124b3c3d0867a806b0ee400080810fee200c09d80051d1a179427f803507b6102c7068e89227201743208597075a00040249199257213b42a692cf002a4964a3640358002017416b84810216383402986891c4208d472c4003807600440028003006a022423e841105ad00d600880030b1600ec2f28005075a000402e80350da21d2c3f38877073e104401f820700b63aa47598031012e44e40898e151b1215340248439126e365a02dc03f0b5e081c368874b0fce004402e859700021904145803100b60174320820700023aac70b80970bbe01248cc92b900a6063c2778109123900fe01a80110da21d2c3f3839f0002017401f803100ee049c04540778da21d2c3f38031002201742148e250d1208d4730403f8da21d2c3f380050002029c02e403b80221794002800100ba00dc01d84070822162c04486d1007e1d2c3f38077014f3acc7138031046a38549d58e6280ef0014044803500221b443a587e7073e00fc02e803100ee022e70b8e290d1208d40ac40898002373c6e981271b9901de008800100b7049c9f28428807700fc01d40538092048c9118319019500fe02e859711d500ee1dc8dc5077208cc71040378002029438a854b038e0754385854519fe33dc21b8d01120e291a008c3b9079e0f4c6e240038a9615242c5840707da000c3f983b30fce50aa004c0010216029475a85e3176e1c1c34d4005800a000402e800908da11cc3b3801101fa42fc74880071c9100260028001001220743a7875100220ee47068e21010e4ec46e24011903a1d3c002805d217e1d4471082dd00020f341e9805b1b89002600285470a92558407e84530222000402e87670092053417690bf1c9100162a585470a9211bc1e7801108a6114400280088023152c2a4881d0ea61d3c3f683b10766157c9dc400785da51aa000c007000201dc01f80370076152c2a3854908de0f3c008845308a200260048563221e0eca008c037000201dc1e7800708de00fc01d854b0a9220743a9874f0fda4a541d84007800201dc02e80530112001c2ad808b002200dc70a8485010e0f3c6e783e50b2e029a000c05d00a60224003855b011615640088037007e152c2128da7265e00042d883c7048e319c06480b31c2a373c75a816d082a2bd2059c05d000e014c2128089265e15642ad8da700020f1c2d88c670192004401b803f0a9611bc0598e19082a34c2059c05d000e014c2128089265e15642ad8da700020f1c2d88c6701920f341238037007e0e6cab384151bad022e271809b209d01de01b80111c2212140458053000e00fc02e8597014e10cc21c80771d4a105413340a78a8e3444003808900a601742a4853109c626041a38d0e8117014c04480070ab6004401b803f00ba0f342f981411c221214045853109c604fc29c84151d49022e01b801100a60f3404480070ab617cc0a08e11090a00fc02e80a71efe10540be8ea481134f3c00340778046060a029c011006e01dc029848508fa385a029c03f00ee054402995630fe61f9c490803680a701dc0a88011006e00fc2a385451d56384c029819d0a5620ec3f6892080ef001c04485310ab213fc008803700ba01dc059848508de38542cb84e51476531401f80370812004470c838b011502ce01f8037081200ec02e86510e2a1c4413b8d451c16350203bc007011214c400881b909fe00dc01f805d0ca21c442a581c703aa1c2c709805300ee3abc20a8b7d1a6235140cd8433086e1b8c99c831111220f548844077800e0224298805d0b36014c0088e13006e0e542a492f30ef226d4730869100ed02260038037007e01742a385490112029c20484151d5e166c37b8d7725e61a444da40a78a8e34f2044c007007e00dc2a5854700a6102469a84330789014e0088037090a384a003c08900a6151c2a28037000e05ba044c5470a8a014c6c040078a8e151400380531742152c6b3803f086a02246a4408b802200dc01f8e131c32162c0c540538116152c2a280531a6e029c21a8a571a9e02cc27185450a92351c2a58d370776391c61b8afd0a8a152c69b85491a8e3f64a768cbe816715242a28d470a9634dc1dd8afd2b22231c69f40a780ba001c04585490a8a014c6a380b30a9634dc21580dd014e33fc69f8543029215fc36180b526510376272849902920fe2059c54b0a8a014c69b89950116001c02e80b309ca34fc2a1814901ba0ebc7b040dd8a8a33fc2a48d4707f202d634881a48167029c2a5854500a634dc2a48d47000e51847fb8430814f1514029854b1a6e15246a3808b09c61094ac8909480a700fc0298037082a022c00880a7016638640cd8e7e81670bec02e40a7807e00dc20480111c26066c73b4053800e00dc2a5854517022e3c0298a11086a03a2029c03f006e) (q (ReplayFast.packedGroup 6 0x1fc414c8f990f56165c8d88fb104fa264c017411982320f948618fb302323edc08d8fb9020e0f3412f841104ea3ec47d080410665046e082827b020d04662f1810b21863ecc08c83d5079e3b740b18fb48233171c7db8fb308fa3ee408c859701d64e7c37c901a823323ac7cc8233022347d476e41099ac22c3c2638d74805f09c42c6802f0466444c1df8f9901d63ea42d7905a820b0ff41f28e8681ff098c4608fa081fb0ffc1a940f18436222c3898308818b402c56740c38186031453940ed8d0e1c02071c51715ed03760bc823d112d032606e8a7501c62e0426680c881c729d4064843316f62e0c07183b71415038e53a80c9099a10e45c040c9a9ae032206ecb6f01ba29d2064cb85170203245c140dd898a2df2064ca75040a03245c3937b16fa229c5ac832f01ba2dfc0098a0b0a7e01bc071843316f644dc3b9876f0f0a203c47084df0845038e2a98a7481bb29d42578b7c81930374064840281bb17ac07180dd01d3318444740e386da038a06ec0dd16fa1964071d0e916b1037694c80cb89fe4f3a064c2a522e6282c19c829f14ea2d94a768b4e818b04d409c8ab6818704d409b8b56818311948a88abf0036057ca7a8320817b008c13e401d81e6007482480231145007635080f3286e171c4a6801c816b1c7439387691375022e89c808a816756443209456814f1da4ad740939daa09bc767400ba1e2002c48d927081232c84745902a81170fe42c38f42806700cc80840898092048418c94d2810f1b141ab808185220fe203fc66d0cce0d0c4c24077a97a1c0a032d0fd11f501864f289d880bb56cc083405b8b2e1c942e140578b2e015a02cc01b1185015e34386430cf60bac88e400180020c02029c00101c500fe00090d48077000493b40378002214a01ac00103ad00ae000875880230ebc354400b80b249c2002cc0108ea24aa001c2ff26310006000800300ba00141ec8597001636fc47582311b69002e00880028003000401a80038006001447a8dc8800b0014005848501e1002e001800100ba002c8508e848017002c000802b1b8a00d608281d08057002c02e802b0d6208dc72c402b80120172005c00100560172002c00300020174002800b1c1a3844015c59f07ae4372005c0050002002c0d787f5000206bc015803700b9002e0028001014a01742a381c7006a025c04980950fea06d405d800b017e13dc85f813b1d1238cc739880904c21ed45f087171436301c602821510e100d6015805d006a00de1d3805d0002012486680371d1a0b1c17682ef1c92396401580010092046431d80fd10461f1415882fd023a25ac710403781fe000201ac02b0002012402e854b0a8a06d400a858124aa2f6401a8e8d1d2210b423681b31ab900d61d3805c8057000c1d0805c801701743209199000600043c0849b07410016001800100ba0014320800b0092466401a803700561e0401d849b1ce900ae000805d0c82466400a8123009200ac974803727ca43342ae85810e3651b201dc00100ba19048cc80490006152c04b80950d9e1e0424d93e51c9a3a8471a8e9d080a1e6201bc1ff219900d60008049006e00d40d790cc806f000400a81230092000c048858300565604030847d00fd00d60008049006a06a48664035800201743209199002a0124001854503d6059424d82ad27ca0d1475082831c6a11f473a826117e9002e000810b001636c41ea80150006384402e854b0a8e165c2d683d9006a38140b98aeb15ca161c215854d001100d60018e1100230f6449c805c8017000c70881d1000100160018001000a384401b81d1000a385423780031c2215242a285791b620f5401d83d90d921342004c59700210016000810b006a01742cb8009000a05cc1ea80030a92151470d87e70fda1fcc40d882b10761344350800b1d3e00462d693108017000c000854b0a8e15242298451001604442b3863107ea004472e8e610b5a0f64029905080230004024805d0a8e151417793ab213e476c0ca86d3029e14b44a18eaa800b004401b83e5007e0012008c037000637246e783d908de001602080030002017400a80571b9216b4029905127be373413b8dd7000a2b6400840538032016a004c009079a0f5402980010216000c000805d00ae37240328019012e02541e48dcd1b724394abc90b1100a0ea46dd4065800637242d6801500ba165c000804900b641441e4905d055a0ed4216866480b700549118065003601240d481af1d95015e00090ed298e015c9384053800201240018e9f25b2373a01fc00108de11f46e78eb3021a43b46c440098082000401f80090a921514062403f8a92151423784d30077151c2a488271056206c3f684510ac60e7a01ac00108de002623e811f1d65001640886eb0a99000e02e80050c8200240018031802a0d7400885750b563a6c1408dae80230d742cb91b903f60a2a001c009000a000c0008037006a00c406680111bad00de0858000806b000c2b983b900063a5400286d10ffa1eac01b4009800a000c1dc83e50012375c74a86d10ffa1eac01a8037806e38642428086806f097c02e86891cd6505c73f40358002042c018c3b91d2a1b443a587e70fee200c0009323006a3abcabc8e3d2802012470c8593006100d61d6800100ba250ca80804907ba3862004c0030002029402e80370012256c72086010c0a) (ReplayFast.packedGroup 6 0x218c42f8af72a86091457d4091806e2b8c21c89f501b22bfc00e8b030e6602448b983392a6e2b2a048c03715c610cc57f861304fe2bdc580951f2a7221ac565881718b60eb4256926b15f100de0488af715fe0074581873322e6004c4fa829f006e2a8c0e2912d10c24514261912b16020ce4565409195ee37bc00e8b0315ee0244064852515160dc457f85eb01a2218c42f86e70cb243a455c40d195fe00747f28b0281232a2ca9e820d157100de57f801d16061ccc14f952f1545009e064814b031500760ae837f06462bfc00e8b01004e4dec19c80130496063c56589f5053e2a8c06c87ac803b00740c782a515fe1cdc55c818f053e2a8c0488af90d0600da048caff031e0a7c551861302ba1a8419e89f5012221848a2888b22de086411d80d081232bfc01fc737225900de01b9243110100de57f873702ba0c8c352865715ed007657f873702ba0c8c3a0833515961a1400e82a505462a2c551861304ae086c43088790c4e1a9413285e50ca200dc35b86fa803b1a840c089f5003a057419a8acb0d4203244868afd04222bec57b817b0a1a066401f809083330324aa58aff13ea1a1439b815d06461d0432886a5110621e43c9825715460a7c54580a9034e0d9456b86c5137105760ae917315fa44740648aff15ee53ec4fa927b15460a7c0c7866f13c505768b9911d0e8253ec0288dd0807f2bfc0138b0113ea007438084ff0e821bec35b856915ae0de40ae80c90e6e2bdc6e8819908662bd4308803e8333552c57f87130d0a547c565886b2b421e4c8bb8ab882bb4d8c4f1802782ba4d8c0cc802715ad05760ae819b0cde06720cdc15d0872066c457818e83370f3428283e282bb066c56b815d033e0474793415d8192552c4fa8aff0cde2ae457b814b0a0e08a41b58a8b053e2a8c06c815d24f62bf20aec19b15ae19bc55c80c90296141c114836b15160a7c551866d0cce2bfc471811d04222bec0bd917306722b2c16680531d6e054c0ae87df15f1066e0cd8026833f009c56b819907c633ac02841998d8a1a1c4a981491cf1009e013953d0332009a0cec2a5031d06660a7818e804f2bfc57e873b019205e40cc866f1572141c57b8361004d06661f180c915fa2bdc28c83cd15fe14145458365228606620cdc11d08ea03243378ab90296141c1a7418f831e2ae20ccc01313e9063e1068a8a80af015c93f418b8a0e00ba049c09304e209b47904069843601a20c1c103053505f6242802e82e7371c795416f8d7638220b6c5231c0210f20b2c5dd0bc2153a0b1c66d1295043e22b8fc9090e423a086c6fb0a8503860868e2e81bb45143e980dc816f304ca0740b5821e46c2028c051114646540ee80230b2a0a9c31091212045023e009844080a3004c028917308810146675843e807b348c11b832301c2014404782c9007a3bfa047c015011e3c8405b8f17265a1ea43f78597008223ac1e68d2f112606642088407090a3b3c0858f1f1e362054114408f8b2e16bc8ac83050bce1532028c2371a460c8c07085af1e460b6c0289159060a539c047822d0045023e05a890080a33c840288f231e2e023c1e680b7112634bc2448477082a101c78f8f1d1d9e049c78d40b784be1a7c14682f10e9a185a047cf210cb607942e3808f0d3e09c43f28ece811f1a847908f23011e0bcc09081631e3a02dc78f848909e5058e0208446816f4cb43d187f3264a46642348f1b0e3e136420380b725aa3b3c3f28ef6811f1a847908f2309064cb43d487ef00824af427988950c6e3c7c767885d1e3901467918f17008208a4247808f1e4201442e3865b0d42058ca1692bd09e6105420386371e3e3b3c78d92d71e39058e12f869f02770a341cc408f8b5e16542e18051879a4154472403d8b5e165c00a8643051600f409d867d0cf61c9c11585dd29e61a1c30a8f19056644940b18f1d03be08a201ec5af0b2e0054321828b00a200f40fd9158807b01441768229058e16bc790858d007a165c00a8643051627444c9854d13c21b2c10b94bd0f524ecc78e405185da08a401e82c70b5e165c00a864305161c9c2e9822b0bba53cc2ed8f210c2a3bdc4f08051070e3c6c2c68467011e085ca068f1c82c70b1c16d82d905923c8c1148eff02761b3c00794f282bf348c7fe8f0682b30a7c12e80bc82a302ac0568402829b032429b84028293046c37a86ef0e4a539a0a3c67928be03aa018c0312616199c56c4063828e018c14f921c828f17d40a0c8f5020d04fe2198200827716bc1038917121504e659c814b0451000e16380030531048e16f82e101d5046e009811a823b10e408dc02307ca33ac08341198a16232c5fa41058a36148458a40ff958a17a4564404783f215b201cc0d901f647dc924402f805e4d4c7d9402f807200bc7dc81051dba011c79e80ff07aa0e8c14c89db1125011e01781e91f7100be0238edd007200bc79e810b04663e64455921d02230a7c0834047807200bc2078f3c805f00bc47a8edc805f0f5420a839500d602940174039807204440238fb502323cf407f8039033e06fc2018233204e3e64abf827c808f00e408c8f3d01fe011c7db8fb3082604447d983d1246a08cc7cc88eb0b2e0a62023c0390b3223ac023861a81ff09c407f8fb88073046479e8fb7033e06fc064841307be3eca017c1071e7a09c42f280391f66066491a80150466))))) (q (q (q (ReplayFast.packedGroup 6 0x34b2123c1fb047b34542658b1683f72c5c0098a6103ea07ec6c3806f022e2fdc14f817501b203ec3b7880f004e091411e41fb83f6357c0098a6103ea01bc89b876f0eea1f4c42384cd1b1a091c2ab84ff0fa254f464b801504020ce40e980f30216332c6738d8f04d6360a123c735048e363c10082638d0e11d20fdc1fb2a7a13346c641fb992e004c08b8bf70046009c53081f5002a0a7c0ba80d900de3a8c07d87730eea1f2c4238091099a363c6c6834b03f6332ca468d7a84c303645e1424b82aa03c2124c15d0f19091e39a911d1b1d08f621983ca843f1cd428d9278822f045c107c20d192d045e12f820f0c0a045a107d53d1b1a4d8c6c384cd162d045e0098a61004e02b46c7900f022e3de41b38ce711da47647cd8b1700de3b5208bc01304be3d7c107801304be4c8c8078d8f058e0a9c013819514c226dc11e8d8722e6568458b808b199601bcad58ee50d3e360c64c934b051a3cd47988ef1022e0fac10f877c847b54f46c6873100262984056851b217a2c5a11ac14b0ec200ba116c0ab004d084e03780f681eb298489b8d5e81bb037414f8071162e004c530911d2b420c748ca8b991b0e339c0ec81db042602a41b282b901ea1f4c1168d83099a44641f78d8c845b1d040098a61002a1b0c30f822d1abe036c4e484ff22e217c437e422d8d8618844c2942081eb004c530876f239d03760ba911d2b420c74a7d80f51732361c6738a6100e203641b280dd0f16483401340f5853e05d458b911d17320a948b98a611b0e0364037822d1b1a1ce407a80e4845b19bc2fb421382ee05e4a2a8ce6840f4f2454740c38186345c0754201802641320ffc08b029507ee39e869109b60fe41d78850828f1b4c0a341f395860ca462e41e996c2014423a41e386de14f20ebc9230d2e27120e8c14b127e00ba079c4db0d0e1be2013c0271762568c00e80f30026294a079c02701ca33e403a80f3010607440f188ff014a075a0f1c0f303a2009c67c807501ee1ddc43580f301ca2f7c0f1844326c6403a0f1c6291a81075e072809317bd0746013808319f201d40728bdf019a0dd4766904d0125039600e82a514a60a7c0ba80d9004e33e46a080730c26011c69f84b129da350c0e88cbc804f00740138d3f03ee004c529806f01ca0a7c6a08175099a48cc25a8d43197a257469d40e581ca08345ef402783c600740fa806f01ca3a8c1638d4103ae10cc6988611226e1dcc3bb878510d643146a293630192009ca17833902aa32f2072c01d18fa0394152829f14a635040f4817501b207cc87481d683e701bc69f84cd0d2a350ca9e816c81cb31f407281e983d243a40eb81e283d307a452988af13c507a669f801d01e613346a181dfaa7a07341f940e597be31f400e8d451a82077c69f80e514a613349148d432a7a0322072c0e513c5077e6a281df03c710e452941df9a822f7c00e80f303ea075c219953d1a620dd446941d781e610cc34640a195ce01d403989f881330264050843083ab036c308804683a707f40c741d1867245ca0e6c33b00a1057628f815c83970a7c618419d8d8e1b2c3c7905283174bec17a411d939a0afa059c2c70f9901c65ff8a9717ee01c42608c0880e301c43a38bf726c630440c5953d178219640ce824508661a441fd8c0517ca2fb41f483d907ca02cc08e8f32833b2f5c2628bf6823b01d40378bd70872287a038c40300e2304408e8bc106de04e208ec11d22e60cec0c5407180e22f040ce818b0e7a19bc19d86b4833b1a440c5cc0f098e2fda038c071023b30242608bf680e30b1c0a5840302662f94038811d086610e41088bed143e067460240718806004c5eb8a1f019a020c038818b1d8d063e8c4808b24cd062e0a880a917c905360a6818b031d05b66e0816d0541071e8078bf7038b403c5fd85e917bd070e4d98174821707f40c38903011606ea05fc9bd120102ee26381748117042c05f86b30d561ac40da92b3218602ec00a8049088633ac1ec85bd0b7611d4a3693a90eaa2324220808b071e13ec10986ff1ed2160c2f4814303860b847ae40bf817606bc0d48015036a01249e7897703d602fc19e812b13a902fe00a80490286160c22040bb835e1e042fa80bb012a02fc0da896506360e620dfc13d057905ce79b8172805b00b413e41b98db60dda0d9c741226104061678100836352f417b41638e7a058a043c741010d028e0f080a283371c640cd409f92d2027a0d2c10322d506860f188da80670104019412583c604920cfd285030a192c1aa419d8a2210820cdc723078504960ec812483330b1417b418f8c8e28d20c5c14d02a202bc509418190f6085443080a5228a26b20aec88724ea072c3dc884281c70a4412d86c107f1024639a9208806f5554519401d806e2bf400e8b0301c60244545803715fa00745818aff002627d42f5827881a30dc40f9851f0bd6172438787f881230a9400e8b03006e2bf44fa8aff053e2a8c93e8af6806f0244064803715c6034421c89f515fe0074581843315ea184406d9265151645cc19c829f15962a8c895914510c24312068c091019200742898b010122032401b8ae3003a2c0c57f843308722bd44fa861101b6499454595a1053e2b2ca9c8aa2812300745818af7012219643298ab92a7a2c02048c03715c610cc57a801d01222a8c14f8a8b15fe2c0c39985eb2546) (ReplayFast.packedGroup 6 0xac3488023029600440e48745002a0a7c037805104020ce42658053045201f41b583611796001436280871f123adc0b1407d8d222eec63782ab09b60202029c0b9026602a4637918109b648fa028c1c90072008c0a5803b053e01bc015801500a602e409980a90996460463784ff09b601448b84053839200bc2658ea3065231bc62c84db00fe07a201dc023029600e400881c903ae00ac02980f90e7600ec03bd24524e900ee0a581c900ee326c0378ea3246600ec017405380a648a403b8c9b133a08a2029cbbb03c62fea01cc01114be00ac0e4805314320a7c0ba86130046283c01c8a650a3e075c41440538046283c0088a5f00722994068802a807300e43628053039a2552029c0390d8a008c51c8ea303a2080435889528073008c5078a45007200440ef4039829624fc1a78a38804700e40a780230022297c01581c900720a7c0ba861303ee020c532403981be008e0fe953d039200ac01c805300461f441918201014201f427f810b01da0d2203ec06f23ba1a548c08845039e02943c288e1025e47441318c9b17f601f41af8ce8814300ac0e4803900a6008c0088745054e1f44191806f03fa54f436980a123ba1a548c08845039e036c052878511c204bc0db91d120fe387c0c3807d014e17ac25b81610f3d029e01581c903ea00443a2920f0e1e182c00f876505c60ed47ae40a18da61f44a9e84ff02160464106850080fb01bc39d91dd1086217c03e90bb004d01f65fd8bcb1f16009a011c015053e008c03e8174810718bc013407d81b21f441a5873b03ea01bca7692450d2a13fc079810b199a4abc6634053802207240158053053e0d2c0ba94ed1991014e008953d00a500e60158011209607240378083007201f4050829f069605d4a768cb6814307240158d132a7a12d468786910e8a2f442f580a7025101f60e4953d20963d940fa952f02ea0a7c2658053992a08345fa40399b16132c68c401180560044029953d00fa326c532803902ea0a7c1068bfa807307240fa80a11a3210cc01382451ac236141f4806f0071028630980d903920c343b7914511160864a7684b9199a1ba46bf407d80a60724015873300fa45cc14f834b040205d430980a10866009c2f4862b10c2451407a81f5030103d65218ac714b1028614f817522e60c8c0158733014203d4521821b04721ebc432912c81eb0a7c0ba81c903ea036407d817500561ddc435887b004d01f607a802b0e66014c00880270c0a071408b807d086609145f48bf3005300a443592a280fb01f45e84117804e07240fa953d015a234c08b808301424984094cc6f06da3c8208bd53d0866083464340f580a6037ea9e8a39041a2862029d0e9002207240158053127e01dc39980df01ea2dcc2198b89004e184406d84a681eb0724029893f0056004403b873303ea54bc0ba80270bd2498414f815081bf00ac0e4801100a601dc399893f03ea04cc06f8bbb01ea31bca9780f9853e05d207ac02b0866321c0138fcf0c223dea06fc0a90bd6234c9308c87086631ba03bcb9d0266326a029d173029600440e4802b064600ec114815500a62e7464d8a65133a238414f878302ea4514309954080a708a40aa805311c21e0c8a287c901e205d414f898d03c60db42014053941e0dbc51c403b86722d9c66681e318b1004610281c90e8a00ac9b1937b0296009c01d832304020ce403b80f5223e0a7c0ba8193022e08a407c801116ce02ac5214011840200540aa94ed141e28e40f7819706c2014c52280df0d8a15a40088a58822f24fca768b5481f308a407c8a0f1472290c1b0821b148a3cec13a82cc81f307d406c80f90ede45148b7823b025246dca768b6719660d8462c40f586ea286410380b9178e03dc0aa899a80ef00ec100802726c608149bd814b039200ac12f89590bda03347a3893f00de23d476a403b840a4652015c0770e8a00ec0158c970026298408b8b9903e2005458b8ea3046a01bc100833902ba332c6c7864502aa1b0c354942f075e1e1c3ba80f480ef00ec0158c97022e363419881fb046a08041089420807700ac64b81a71b1a0cc40bb81171732360c0bd801314c207c458b8761046a01bc100833d041e04e41b08ce70ad20a7c03b817506fa036401d815721ca35ea107c02b041d069e08b8b991b0605ec0158c97002629840f88b170ec23a8c11a806f0672332c0aa837b007603640ba829f02720dac038415d8056325c08b815d173105de08b8b990056325c6c7815d86de04e458b40dd82ea18841fc402b962e045c5cc801314c208b40bb801301ba05746c68a6100560a7c0ba80d9043622820bbc15d284100ae08b8b990056363c0388371002603740ae8d8d14c207c49e784ff239e44cc3b887cf22820cb4a0281a70552339c0bb959d0a8103760ae8d8d19962c5c19a84cd22e6361a015c15d162e0374665815506f6004c6c68a6100de045c5cc81f1099a361c8b9802704023fac108876f1b0605ec0158d2d01b610cc6af40dd866a03720aed0e91b0e0cec0ae8d8f0cde07a411e415da1d2361c0098a61022e2e640f8815d24ea2fdc423829f0eea05d41308b16848f19bc0f4420f841e01c20fdc1170bb219e40a5876101d5045e0fd811700e107ee0fd8d15048e361c58b801314c245cc14f832302ea036418687730ede1f2c8a282650696092c665426583f6)) (q (ReplayFast.packedGroup 6 0x26419c833b11ea052c47e92e9011607f40df90e700260014040843f0cb60794041829f005a0974acf91a502e62c4c0538036810723d4100839901de188418d854f2522066ca718b1304de02a2040c74501320cec0a580130116001419c92e921ce06fc47e88f50d560804004935307b211d404e83990102087405089df00e2020c05c8bb914262f144bd8a848173359476984831e45020e4ef82250106399411f408393be020a054c17316260894053cf8f08de24ca050c16504b5027604c833b0296004c19c81bf011623f414f80bd02ca09747298358813300243a287d10706052c0ec88f505e6048404b85bb0b7a041c2fb89a104a2230a04bd17314c5020e1128f4f1305020600a80bf075621a203fcc57182e320451a90d318fd01f6045909e80d30a44105406381fe0072029c12304520b94467401799c2280a004c053002e395c00b85970b82008c8ca85ab290a3534031917303ba01a42e387d5001211044d5809904f901a600b94090b2e521400487c10881018e01182c080bb12bc2638a6880a7008c0a040178046014c02e8063054a45cc03f801700d22b4457489ff165a2ab4192861303e6222c337914516622184399912c80d3005c03f86ad00460e0c0ec917300a601743e882a5002a018c328806906520cbc6698b6918ba19bc3348cd7000a328c3998cb502f20da40b74069802e01fc35680230706076c8b980630b2e170c4cf8329197212e4667401780a6017400b82a50982001200bc02322e6014c02e82a5002a0204034807d0b76005c00280830ea901f604089d280d31ab4011838303ba07640f6917300a601743e882a5002a1a9c2cb85750ed2196c4b48ca3010e01f4181875509fe01a203ec01500fa13fc4df407d80d223e403e40878c32408a040c6ad00460e0c0ed86a70b2e267c86584a480ff1ab4011838303b607648b9805300ba1f44152801500c6463c353865100fe19bc00280810cd2328c04383d90949021e3aa80831f2219dc7e181790e660da435d8ff11c122ba2041c4a9098227ec591927d155102062cb85c3133e020203fc0230d5a0e0c0ed917300a60174152859700fe170c4cf800501032454255407f8b76008c8b9805300ba1f4415280150296001448b81d1046a00bc305848126ee526c09a813716b901f634b8069140229f459a824915b901a67b8882880c7014c3538023290e018c2dd94410c861e3c03486a700461ab403e935480bb008c02e407d8d4e1ab4011921f0d16041c1c181d9194501a635686a70046521c03180530b765104321878f12d2082474985970cde0ad415b82ed03162d843e88383054e07640ed80bd15e20e4c96d88d480c71a9c011859711d60c7c0ed86ad0705016e077902280a723d4011811080a33b6c76c8341045100c63d8906480471ac42cb80230d62165c028867b00621e849e740318d62165c028867b281200c2028c6b102e100ee2c68c82806300542cb8d7d0b0a395c29d866b0b5a1252011c9dd0b81001e08380230faa3c4c003935307b23c242938f0b0822101c7668f111e1a025c89c81130a9a049c7878031092600ec09f83f90de6366c2f48d9d164613346cc403b820e008c3ea800726a6149c7668f131e12101c786913908223c4404b81130a9a16ac4e84031820e008c3ea800726a63c242938ecd1e26104478884071e1a049c787846f2272025c08983d91e160f342cb8e4b0e3616ac35784a103c2076c0f380631dda115418b8efc800f4d4c7848023079a041c3ea8f1326561fac42c825f246a00c476682751e0e3bd416f82cb0b9e00bc77e809d000e3c42018c10704be008c1e69235058e01043ea8f1326561fc43b687e7219e1fac2c5859700623bd4783835b1dfa190c104867a8063216412f92e7258a4c3c6ea8f8d03e21ccc3a480e480474d4c01185c70d5a00ec013402380623c4c9a98f090822101c78880231e1900ee784847d02fa11bc7888f0f2572139402d4023a6a6008c01cc5cb1351008e9a98f090b2e172c78582fb1e2623ac77680231d9a17443f3874b222a237c2488b1f1e1d008e2cb9139012e246408985590a9a21ca008c3350331001601d8005067600e400881c9005601445fa829f02ea184c029938b0e8a001419d81c9002200e401d805117ea0a7c0ba802b0c26014c35a80d906fa01bc1c181d900462e5c0eb80151eca362ca978d130cd2328c67280691af20cdc9198cc880d31aec0bc8157138200d466487d91b7a22ca029c6810d261a446649503065201a2028c011004600ec7b18b97000a0cec01c81c903ae1d1401580510d2212ac008802300763d8c12f8005005601f46c585eb019a014a03ec33b048d014e0b685430c0a3e52028c25f002a4e2c7b28d8b0ef617ac4698d81249a35740ce80dc8077001419d8039039200ac01d8175008f0a7c0a040058022008c0028b950022008c0e48039000a011c0a5805102664eb2028c02b0392014419c84b50322331464894ed24c605d414f8bf080a3072401784b51d463242023c14b008e0722002c023029600e400881c9000a011e5cb8c950266011c751802e808f04cc19183391992055447082290f060dac8a287c917ea03c407c40058072072401187450056001403784cb16e600ec0ba816103aa2e2201dc0d90c2601bc0234005807200ac00281750f7a009a002c03b0072) (ReplayFast.packedGroup 6 0x1adc428802b004e060498188b52632036a0c0c973139e00ac37d83910d6e0b8c06dcb5b021a324c06d8c8682fb0bbc026417bab420a7c0588021853e00820bbc67928be42720b2d1731af905869568d7c82af002400281630e824d8c0b0856b0df6023c35f84251ce104ce0b2940881e303cc2f5810e818b00bc2f580a8805f2bcc9eb8d2b2b4600bc07880a9018a171c19c8cbb29da072a062c02f0b8e2f6c19d820d18f100be0ab802e8087010c0c181ad02650156165805480330064111825c80cb08cc3b54041848240dc801403d9eaa3d5c2038f528073272c008402fa3ea001e00393531e11001e003815d1e25001e1ca8177000e3c442088041007a09bc36f802f00ca13cc77a82e111e60172017c00708fa3c42003c5e5072a001c693802e800f047c003402f872a00bc0bb4007872a001c137803c805f009c08f817a800f001c78a8f09005e031424788e5285a13cc1e684071e2200e4786417b82fa3c220bbcf090bca349c766827100123c5401e80050b52388a0acc73102b21c4c387944f0d490566398862d10ca218c43e885f02b105ce769803c82df17a4287841a81b7036c17340ff8202001426380fe81f3242407c40a183e2028202dc62100b5001e011800682db23d479c4163836605869b1815a82bb056c100917282b7046c05340e381c609520acc7052309025600e806f0129055e03780f08027004c4a3402d802600b201bc013006d02c600980b082ab004c0ac414d8026053205ec0130179053e009859c8273004c1ba413780260d3209ac0132031005600a85808267004c12c412f80260a22096c0130d3504a60098922824f004c45c40178026005a08cc015126d045e00a82ae822b004c9914113802a51b2088c01313f1043e0098a00821b004c51c410b802627ba081c0131445040600989ea81ff004c51040fb8026289a07cc013145503d600989f681e7004c50240f180262942076c01313e503960098a4281bf004c4f640dd802628ba068c01313fd033600989f08187004c50140c1802627a204cc013145902560098a1680f3004c4fe40638092018a02ec0091fea026478a401794ba017400b89f880a3181c79c403d807a033406c83df1e2e0f340118f2309060144472889304520b1c169808b00920302028c0d907be3c5c1e680231e46120c70d87e70e96080479080cd0b260e141ec8f190026097c4f0820d012a014403c8eef0452445446f80c309223c7477f812d01a1033601e80051d9e03641ef8f17079a08040118f2101263c8c20a85d1285a48d43f3822905a605c486780cd1dfd00f601e8f0681b300142e340d1879a237c78e864d232503361749397067e3e3409e8ef681871f0c08a89110c7208849af40518402024c02889e0813b0a342a8833506fe0e0414b85b3013903064038efe817f4fc411340b9834a041a055c1bd0376347c18c846081532bbc0028d2c814f004c22140a3802610fa010c25d00421fd43e3408584d2040203cc08b01090116045893080170114081800b00f2441a028c28d0aa20142032c065110900ee889803b0f4e159c49a40a1815628fa04ec0a31b95019e33c80c2803702747ce8067003602848c7828d20090286a7b801b913e11ac1c0801b062649ac050829529e60304273837f1239006e1c0889f231e439c14a801b014216844cb4067870216e402f822b00ce257c44f846b07f20dfc0cd40a1913e11ac3b183f909ca118a04ec2190466137447a809c807709bc36d803a813b3b84800409984623bca00fc971003d025e28a8a76810f009c00e8135019100962f68024810312cc953872880ff3a5c0d194e280c753e40a54051812a014202cc30b00b24d02028c275097a40cc1c083f8808f0c2c1bf8381169900b68148442800b00b40028096805b00145b08047054e1f543a28009005a1f448b99353273e04340534047808e00160098201013a028413e809d04020cec028829f26a6002401684750672029404c800500fe020455a8ac5153a2b240318fde80ff290451e8a31144a28dc03f821b0f6e47ca040c33b06720c8c0fa806f01ee1dcc3bb87af10d608e4040807f18c648cc6114081983e086c62f407f8e664314896861118310016028801500fe1e3c77d9353001200b405380870c32079c2a7959b02b6001203fd353001200b419c833b00a20264052809d04020a7c05384ff08ea02042198fd100fe001408785a500c617a436b8a3d217a329a040c745085e0202050d35300120274028801502ca1e3c01680a9040211d405040a9853e0272050c33b06720dfc05385710141029e23580048143001444f85410382567c22d8314813b00149a98009005a0ce419d80510132080423a8617021d014619d8339005a00249a9801300a2026604c931880a308049a9800900a20cec016809d021e16941378bb5098a2a1204ec01300090146009833b067200b4004935300a202660e08081913e0012028c25f002647d419d8201005a00249a986a10102001408785a5013200dc04e805109ba3caa028c5890db618e432e88750fc20dcc2438050813b137478040998b4a0aec26e805505c63eb2041c033042d0206009833b005a002498c803723ea08049a98275000a11ac44f86ab0e8a06341a9829f0b4a0dfc32d8571010242d40cd8725135e0d8a040d59f0ad21502016c00926a6))) (q (q (ReplayFast.packedGroup 6 0xa601386a1007e007c0a88029150207c40509261021210cc01740298392009c302803f003e054498f8076803f00a4350801f0bda019c02d802700da2b84314886b0fc6072410680372b42091456a832b16561a140bf86bd0a124cec372406d803e17b4014806700b60024013824516561d1c9e3860503fa00fc056818f073213fc31485fb039221ac587880d050a538420e406b804e19e202dc399001a019c5988163164a00a400f85ed007e02b431485fb10d62c243bb80f700e62bb40ab805a80cf00a400f85ed007e02b400686d30c0a019c122806d155a18a4432886b10c61f2c3bb885f01ee01ac56d8367020a3e2a035c06b03fa24a49b083ab051e0a3433082370466054c7f9929b07023b14568406d807e222444d8adb10c249049b040678052007c2f680670a1e1ae40e4865301d22362033c06700521cdc00f85ed001a2c9458392a310ca218c0e4887d10be1484329944311b2568c36a4067803e17b401f80ad001a019c592862910d61ddc07b807308662baa033c01f0bda00fc056800d0732019c314886b0eee203407b816f00e60f9c02d8aec80cf00a435092aa8053007c006806700da2cbc1228b2900524aac58640298e6617b4014406d803e54f4106803680cf0014026cb37004e2cba00fc01f004b001454c401f801a2a540138a9b0bd218a4431885f0e6609140658a930d721b843298a8e801b00fc00680ad003e2a6c6c885e904f1007e026801f007e00340568555000a058c54c8a93099217ec5448a8d20d6055c117401f807e0034056804d03f21cec54186130c5e2a6c0b18a930a06495a006c3990aaa023c03c803f001a0134012851b0a2a016c0ab8b1a801b00fc0fc8067153636442f48091042a21144218a83104a202c20e841b07ce01e41e6807b083e391c1d683bb1522087c00f862f039e035406b858f0e26183c3068497230201b4006407b807e07e40338a9b0122211c43385e90e764a8c54640798aaa029a033c04d007e155404780a702c6055c549850327a62a0c72380050776507454c404d8aaa01342f68005180101362aa803f02a2029c047807b009a100c541851d11d2210c405841b07ce391c1dd879e809b00fc9158097007e00960fc8024807f013401380f300ce030400e803f263e04040788605015e044400280c300ef194c0048f96809b00fc08080670182043c068812902221464012801c807f0a7c06f807701a2013401b810f000a030cad0803f074a0332026c07901e601dc068806701820dbc087800501860cc4065804c80ef043c03c80f30e660a7c06f806700ee030203cc29f01be019c060810f004e0344094801d0a3a45a44238867000a00fc0614067800a019c04380d080cf01fc002802700ce19e4088803701e6030c32a810f025a00742f48521213a14cc03c8287086603d203fc0050222030c26180ec80cf01fc0334087818612fc088407f80fe0074087802701e617a4087953d2b420a7c06180cd01be184c12b88610c4901fe00e810f020217b4033802701e654f4ad091730186033419186850dca194c088406781a20444a9e84bf0185013632a8158806f01fc0268433000a00dc09b8abc809b00dc04d81c8806f01fc0028131010e009c06d803700ce10cc0268b63190a323c050c0a10eee21ac703404d806e036c03f8005004e19e4098804d01b603142f4807f000a517c0138067025a00dc33c814d263e3e5a062c07f006e001401385130191019e03380e3156d019e01b807f000a009c098814b099e019a01bc0050b8e01fc01b824522e6001419e829f01b604c40438433018a0edc25d8e3b1911031603f8433048a036c0028131004e2b243ca801d15760a1c560403780fe036c0028131004e00dc09684330c2e03145648795003a2aec290828702ee14cc56040c580fe009c01b8617086604b406d80050cf204c4043806f076e05b43298c8e806f038403f8005004e19e40ae80e31a2e031401b816c81c70014261813081c3001409884c71509036e0028131098e2b1204dc0050262133c6374087800a042c09884c7021901fe0028576801b0e2403f83f5001a1fcc3ab87e70f3a11341cf407f889e1f9c1cf844b089246d2003c3e5000d01360a586a1028e45cc14f83230386184c02685e9010d01360ae86a128be05b4312812f10ca149443e87051c15009e9b1873f279e009c06d813f023e038402687f5029200142b586fb02fa1b0435f807f2b4205ec1cc80e30eba053a03fd363004e04fc070873f279e1bec35f86c102fa15ac298809b000a01340a487f5023e036c27f95a102f60e64071875d03024d4c03f40e181c2009a0bec13f004e4f3c298873f26c615ac3fa8f4282933c9c09fc149279d036e12f83bd004e036c070c17d22e5036e9e7802704be20644ef873f26c63c9c2b587f501c5026e8d292b90d7e1bea013d17300464d4c8b9820101b64f3c298855b0e7e4d8c09f80272b4207242b482f70df621448df82032606038404d8e8e827f036c9e785310362227a06dd17301b64f3c9a985310e7e008c44f813f0e4e168455f413fa79e14c49a980db0046227c0ae855b0e7e4d4c37d88510d7e066c0d0846307b210b422e40dba79e4d4c0ae85310e7e4d8c8b98023000a15a40c188510b8e10cc09f80da8307008c2b5418180e22f1c5f48bf917960e345f940db8df6) (ReplayFast.packedGroup 6 0x16da003c007001e00dc0008023008a0bda00cc00111ea224c021808d009240043318590800f4d4c0078037067600dc13e825f0b52008c47a92b112fa085c3d487ef0f4e1f74000829f1ca2001c91a839127da0d4a007c00111ea0b1c00e81ff04fa008c099801102e608cc200828d269216bc2fa805f231e003c00c837f0cc2135a00ec00100464c6200dc8f52562006c0328092803725f447a9235042e0124021801b20021e9c36d87dd06ee0dcc0ca833f0d1d006e00088f50b2201240468043010a4002003c09d0092010c47a802320021b6c0b88133058e097c19a800706e6065419f8020802b00440b982330801004600082e100a900069a98011006e083400880370012000447a80050b8e05c400d828d016a009400a80b3020e251405e401b800a05c42e38011006e0024000801b003a04f433f939726c200dc00e811b11ea0a7c2b491a521ca02dc0178f592001007647a8052803723d40af82e100b90046004800111ea00cc10082e90036097c001833b066a0dfc1c0802b02e20a3c148812500d200440f582530026007200dc00900660ba400d82c7000200ec01a809d23624fcc19f85a9112623d4100897d01061e8c86787a904fe0a7c2b4801300e2007c01f8403007200c42f48f87004e1b6c49e80ea806b002447a82c700660ba400d803b0b52224c8008043040225f404187a710aa012444c86370db600d43ee8001053e001c1b98195067e4c7c96581391f0100ee19d8032806b0cd4019c8f5020e0a7c000402b91ea0184119869e8003000402082010056048409e807d016100ae02080470732097c000803711ea002400281230d9a16a411488e5119d001e47a9001008606e4024400180820cec10082c705d60ba42d4839904be0cd4023817111ea25f404187a70fba21541bf8033000e0df400d88932002010c024889900761b6c31a86330c6e0dcc1bb865f067e00ac0bc873725960b1400089b11f8a034c0b58034809323d479482331ffd010e47a845e8083010c020804b01b1010e02181fd009a013c02482f8809f23d4328864300ba26440c280be809b010c3e880508093005406c404380120104021917302ba23d4002817128264e5c7498569224a020490e8ff300ba1b6c0af404380820bb403180430732057402082ed12fa0b1c12f88f52562085c3d387dd231e00140b889cd067e23d47f9805d009a057a021c041063a010c02494d280870e6406c800528121fd40aa40418012009201fced11e523e3477c403d808200f2013cf7310fe405a00ec04f022d001e00380051562007402b8c4e803b001c002803f156207d403785c7003a001c628802718a61ccc2f48f41086630fa01fc007000a0372003c01d000e1a8401f88a501f100fe0038043007e01bc550805908662a9202cc00700b200fc03780a10bf629bc1228aaa807f02ec01f4007800e016c05d8aac80b71a84452400780d61a842e38067006e016c32a8331004e1a8400382010cf200742f4816c80d702ec5574067803a016c0ba865322e60cd419184c7155e2a7c2f48f2e80b7009c05d8ab280b302640378aae803b03ec61c801d00b230dc0028c3b0b520edc61684331865016600e8057898205d200ac005002a502402b828d2692394c0fe891c80af0014095804b000a005402c8597028205140b893c70e36015a02cc141000a17042d685ab009600540a281710012015e0148057139a255c8b9901480af093c8b981131af900560258143028a046c0028171001200a402b827d036a0a0c00a8089035206bc16a811902c200a438d871901564a1408e405786a2041c1cc9373019d012e08d800502e2242c9ce8107009600a49cb9413049a0146749816480974e74083804b04f9013636d8372809701248688028808701cc03a803e8073040c0378a9a805f07245fc84bb17e1006e00d8024805707c40f7803e80530bcc8538036803f004c47640038006007c0ae89de803f097c09d40038012097c1cc800b00260a54149802507020dfc0018039006d005e00485af0006016417b803680175254045800b020d004e0098185263d004e0098107002e07f406340178172004e98f8017006e004c04581d303fa001419e801f129e0b0c0b3931900d60834835401f851e0e6200bc01307320a3c00981d3129e022c00f801700460bda00bc115066a049c0b4804b07020e640a98323014a0aa403482eb0d0212744d8889f038e00ac314886510d61f2c3bb830704260392009c1fd0052031ca1182eb03120cd494283990e461c840cf93610116074c002801f02ba049caa284690eba028c1e6802f03ce039c14984a300262d7c00b89b1038e01bc028869f1dca2394794402f929e0a74639893a80534a1438c83990e46508c0e981fd05fe0a4c00480370116010c029402585320be401b401f8d8a1d04013815b0df6015c98f400d803a003400f80052841007e01f800d00e202b40138605166a17bc00f8a7d263e493a00fc00d000a2ccc0388027166a17bc01f80ad048a2c9c28786b90392194c46c8891101a5174054843328a62c2a006c00d0052007c0028b2e803f00340148025005e007c98f803f02a2009c002860514fe493c0264029805200be00685e90bda2a540138a9a80531cdc01f801f263e0034014815b152a29ec0479411155a18840778445005a08cc4ef891f0ed5)) (q (ReplayFast.packedGroup 2 0x6c00688f50636006407f87f500de03f2001c38106fe0e6414982950006002c009801680070e6414a829300060e041bf800111ea4d4c01194090bea07ac00782c7002205cc19e80950626027c45b400f86fe0e6414985f503d6008c14a8381000200dc19a82f721ce003c0d590ad255a00b2007c0370002) (q (ReplayFast.packedGroup 1 0x54000803705ee002c00d800f0486277c000803705ee002c00d800f04860c6c86c9499001a091409a400f91ea0d4c119803c801b00dc00082f70016) (ReplayFast.packedGroup 0 0x5740018001001200a2001c007000a0e6400088f50b52000c9a980232812)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31590 : (runProg 6 (evenMask 217) (s31590,get4 s31590 0) p31590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h76 h82 h84 h88 h94 h96 h102 h104 h106 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z7361,(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4748 u76 76) u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1922 u102 102),Z5406,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2801 u120 120),Z6096,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3862,Z7746,(R (R Z191 u76 76) u84 84)⟩,⟨Z1141,(R Z4920 u76 76),Z1141,Z1141⟩,⟨(R u44 Z2149 44),(R (R Z5556 u102 102) u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3018,(R Z6531 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4118 u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1357,(R (R Z5027 u76 76) u102 102),Z1357,Z1357⟩,⟨Z2349,(R (R Z5758 u102 102) u120 120),Z2349,Z2349⟩,⟨(R Z3228 u94 94),Z6808,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4562 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5161 u102 102),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2536 113),(R Z5843 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,Z6995,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R Z7567 u94 94),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),Z4797,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2001 u40 40),Z5429,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),Z6255,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3915,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1211 88),(R Z4956 u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2237 u108 108),Z5575,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,Z6587,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),(R Z5045 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2365,Z5777,Z2365,Z2365⟩,⟨(R u127 Z3253 127),(R Z6837 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨Z1737,Z5183,Z1737,Z1737⟩,⟨Z2594,Z5864,Z2594,Z2594⟩,⟨Z3467,Z7070,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3758,Z7622,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1032,Z4825,Z1032,Z1032⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z5488 u106 106),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u113 Z2946 113),Z6348,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z285,Z4030,Z285,Z285⟩,⟨Z1285,(R Z4974 u76 76),Z1285,Z1285⟩,⟨(R u44 Z2255 44),(R Z5623 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3152 127),Z6700,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z485,Z4318,Z485,Z485⟩,⟨Z1452,(R Z5081 u106 106),Z1452,Z1452⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R (R Z5799 u102 102) u106 106) u120 120),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6891,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4678,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1808,(R Z5337 u120 120),Z1808,Z1808⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u120 120),Z5984,(R (R u116 (R Z2695 u84 84) 116) u120 120),(R (R u116 (R Z2695 u84 84) 116) u120 120)⟩,⟨Z3543,(R Z7127 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7691 u94 94),(R u65 Z127 65)⟩,⟨(R u18 Z1081 18),(R (R Z4886 u106 106) u120 120),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2128,Z5519,Z2128,Z2128⟩,⟨Z2989,Z6463,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z328 79),(R Z4084 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1306 18),(R Z5001 u76 76),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2319,(R Z5679 u102 102),Z2319,Z2319⟩,⟨Z3198,Z6738,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,Z5113,Z1506,Z1506⟩,⟨(R u49 Z2510 49),(R Z5822 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,Z6940,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),(R Z4722 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1857 104),(R Z5385 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2744 113),Z6039,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3604,(R Z7296 u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,Z7397,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4754,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,(R Z5412 u120 120),Z1931,Z1931⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6127 u94 94),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,Z7758,(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z4942 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,Z5560,Z2153,Z2153⟩,⟨(R u63 Z3036 63),Z6539,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4134,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1366,(R Z5032 u76 76),Z1366,Z1366⟩,⟨Z2353,Z5762,Z2353,Z2353⟩,⟨(R u63 Z3234 63),Z6819,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4584,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5165 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),(R Z5848 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7010,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R Z7580 u94 94),(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R Z4806 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2007 104),(R Z5447 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6279,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z261,Z3978,Z261,Z261⟩,⟨Z1235,(R Z4960 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2243 44),Z5582,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3101,Z6607,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z449 65),Z4274,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1402 20),(R Z5049 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2369,Z5784,Z2369,Z2369⟩,⟨(R u127 Z3258 127),Z6846,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,(R Z4640 u120 120),Z702,Z702⟩,⟨(R Z1762 u106 106),Z5192,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5871,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3495,Z7095,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7641 u94 94),(R u65 Z66 65)⟩,⟨(R Z1046 u17 17),Z4860,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2089,(R Z5492 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2955 113),Z6411,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4044,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u18 Z1290 18),(R Z4978 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2259 44),(R Z5634 u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3163 127),Z6715,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4344 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1470,Z5086,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5807 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4686,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,Z5348,Z1815,Z1815⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u120 120),Z5995,(R (R u116 (R Z2699 u84 84) 116) u120 120),(R (R u116 (R Z2699 u84 84) 116) u120 120)⟩,⟨Z3572,Z7135,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R Z7697 u94 94),Z139⟩,⟨Z1085,Z4892,Z1085,Z1085⟩,⟨(R Z2134 u106 106),Z5528,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2995,Z6480,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4096 u76 76) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1317,(R Z5015 u76 76),Z1317,Z1317⟩,⟨Z2329,(R Z5692 u106 106),Z2329,Z2329⟩,⟨Z3203,Z6764,Z3203,Z3203⟩⟩,⟨⟨(R Z562 u76 76),Z4454,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1510,Z5123,Z1510,Z1510⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5829 u120 120),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3375,Z6961,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),(R Z4733 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1873,(R Z5390 u106 106),Z1873,Z1873⟩,⟨Z2767,Z6056,Z2767,Z2767⟩,⟨Z3633,Z7322,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7424,(R u65 Z20 65)⟩,⟨(R u20 (R u18 Z877 18) 20),Z4764,(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨Z1941,(R Z5416 u120 120),Z1941,Z1941⟩,⟨(R u63 Z2814 63),Z6135,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,Z7774,(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z4946 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,(R Z5566 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6555,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R Z4154 u102 102),Z406,Z406⟩,⟨Z1375,(R (R Z5036 u76 76) u106 106),Z1375,Z1375⟩,⟨Z2357,(R Z5769 u106 106),Z2357,Z2357⟩,⟨(R u63 Z3239 63),Z6825,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4600 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5169 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5852 u106 106),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3455,Z7025,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7588,(R u1 Z37 1)⟩,⟨(R u20 (R u18 Z972 18) 20),Z4813,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2029,Z5472,Z2029,Z2029⟩,⟨Z2912,(R Z6307 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z268,Z3998,Z268,Z268⟩,⟨(R Z1259 u17 17),(R Z4964 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u44 Z2247 44),Z5586,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u116 Z3112 116),Z6627,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z470,(R Z4286 u106 106),Z470,Z470⟩,⟨(R u20 Z1409 20),(R Z5053 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2377,(R (R Z5789 u102 102) u106 106),Z2377,Z2377⟩,⟨(R u63 Z3265 63),Z6861,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R Z4656 u106 106),Z710,Z710⟩,⟨Z1786,Z5327,Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z5959,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7107 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7650,Z88⟩,⟨Z1058,Z4867,Z1058,Z1058⟩,⟨Z2104,(R Z5506 u120 120),Z2104,Z2104⟩,⟨Z2965,Z6444,Z2965,Z2965⟩⟩,⟨⟨(R Z299 u102 102),(R Z4058 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u18 Z1296 18),(R Z4987 u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2263 44),Z5643,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3175,Z6721,Z3175,Z3175⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4366,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1492,(R Z5095 u106 106),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5812 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R Z6921 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),(R Z4698 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1822,(R Z5375 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2719 49),Z6008,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,Z7150,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3847,(R Z7722 u94 94),Z159⟩,⟨(R u18 Z1095 18),(R Z4907 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u44 Z2139 44),Z5546,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3006,Z6492,Z3006,Z3006⟩⟩,⟨⟨Z349,(R Z4104 u76 76),Z349,Z349⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5019 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2340,Z5703,Z2340,Z2340⟩,⟨Z3214,Z6777,Z3214,Z3214⟩⟩,⟨⟨(R u44 Z583 44),Z4466,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1520,Z5149,Z1520,Z1520⟩,⟨(R u113 Z2528 113),Z5834,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,Z6980,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R Z4738 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R Z5397 u106 106),Z1894,Z1894⟩,⟨Z2775,Z6067,Z2775,Z2775⟩,⟨Z3641,(R Z7332 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R Z7442 u94 94),(R u65 Z24 65)⟩,⟨Z917,(R Z4792 u106 106),Z917,Z917⟩,⟨(R Z1945 u40 40),Z5423,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2846 127),Z6163,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,Z7839,(R u65 Z232 65)⟩,⟨Z1168,(R Z4950 u76 76),Z1168,Z1168⟩,⟨Z2229,(R Z5570 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6567,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4178 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1388 u95 95),(R (R Z5040 u76 76) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2361,(R Z5773 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R Z6830 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z682,(R Z4614 u102 102),Z682,Z682⟩,⟨Z1729,(R (R Z5175 u106 106) u120 120),Z1729,Z1729⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5859,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3462,Z7056,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3745,Z7595,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z4819 u106 106),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R u104 Z2074 104),(R (R Z5478 u102 102) u120 120),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2921 49),Z6335,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z273,(R Z4022 u106 106),Z273,Z273⟩,⟨Z1265,(R (R Z4970 u76 76) u102 102),Z1265,Z1265⟩,⟨(R u44 Z2251 44),Z5613,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3127 63),Z6672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z478,(R Z4302 u120 120),Z478,Z478⟩,⟨(R u96 Z1427 96),Z5074,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5794 u102 102),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),Z6883,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z719,(R (R Z4664 u106 106) u120 120),Z719,Z719⟩,⟨Z1791,Z5332,Z1791,Z1791⟩,⟨(R u113 Z2636 113),Z5971,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,Z7116,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,Z7683,(R u65 Z116 65)⟩,⟨Z1072,(R Z4876 u106 106),Z1072,Z1072⟩,⟨Z2109,(R Z5514 u106 106),Z2109,Z2109⟩,⟨Z2984,Z6455,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z308 15),(R Z4070 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1302 18),(R (R Z4995 u76 76) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2295,(R Z5650 u120 120),Z2295,Z2295⟩,⟨Z3194,Z6733,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),Z4406,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5106 u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u104 Z2494 104),(R Z5817 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3327,Z6931,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4708,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5380,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u113 Z2733 113),Z6024,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,Z7162,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z174,Z3858,Z7739,Z174⟩,⟨Z1112,(R Z4916 u76 76),Z1112,Z1112⟩,⟨Z2145,Z5550,Z2145,Z2145⟩,⟨(R Z3014 u106 106),(R Z6512 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4111 u76 76) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5023 u76 76) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2344,(R (R Z5754 u102 102) u106 106),Z2344,Z2344⟩,⟨Z3224,Z6783,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),Z4498,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5153,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5839 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z6990 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4744 u76 76) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,(R Z5401 u106 106),Z1912,Z1912⟩,⟨Z2779,Z6079,Z2779,Z2779⟩,⟨Z3647,(R Z7351 u94 94),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7375,(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R Z4749 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z5408,Z1923,Z1923⟩,⟨(R (R Z2802 u102 102) u120 120),Z6099,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3863,Z7747,(R (R Z192 u76 76) u84 84)⟩,⟨Z1142,(R Z4937 u76 76),Z1142,Z1142⟩,⟨(R u44 Z2150 44),(R Z5557 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3024 63),(R Z6532 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4120 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1362,(R (R Z5028 u76 76) u102 102),Z1362,Z1362⟩,⟨Z2350,(R Z5759 u102 102),Z2350,Z2350⟩,⟨(R Z3229 u94 94),Z6809,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4564 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5162 u102 102) u120 120),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2537 113),(R (R Z5844 u106 106) u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,Z6997,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,Z7568,(R u65 Z29 65)⟩,⟨Z960,Z4798,Z960,Z960⟩,⟨(R Z2002 u40 40),Z5430,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2855 u120 120),Z6256,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z244,Z3959,Z244,Z244⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z4957 u76 76) u102 102),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2238 u108 108),Z5579,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3087 44),Z6588,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4258,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z5046 u76 76),Z1394,Z1394⟩,⟨Z2366,Z5778,Z2366,Z2366⟩,⟨(R u127 Z3254 127),(R Z6838 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4634,Z693,Z693⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5187 u120 120),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2606 49),Z5865,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3488,(R Z7071 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,Z7629,(R u65 Z62 65)⟩,⟨Z1037,(R Z4831 u106 106),Z1037,Z1037⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z5489 u106 106),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u113 Z2947 113),Z6404,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z287,Z4034,Z287,Z287⟩,⟨Z1286,(R Z4975 u76 76),Z1286,Z1286⟩,⟨(R u44 Z2256 44),Z5628,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u127 Z3153 127),Z6711,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z491,Z4322,Z491,Z491⟩,⟨Z1455,Z5082,Z1455,Z1455⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z5800 u102 102) u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3296 127),Z6893,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,Z5338,Z1809,Z1809⟩,⟨(R (R u116 (R Z2696 u84 84) 116) u120 120),(R Z5988 u94 94),(R (R u116 (R Z2696 u84 84) 116) u120 120),(R (R u116 (R Z2696 u84 84) 116) u120 120)⟩,⟨Z3553,Z7129,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R Z7693 u94 94),(R u65 Z128 65)⟩,⟨(R u18 Z1082 18),(R Z4887 u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z2130 u106 106),Z5520,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2990,Z6471,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4086 u76 76) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,(R (R Z5012 u76 76) u102 102),Z1307,Z1307⟩,⟨Z2326,Z5683,Z2326,Z2326⟩,⟨Z3200,Z6744,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),(R Z4434 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,Z5114,Z1507,Z1507⟩,⟨(R u49 Z2511 49),Z5823,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z6944,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4724 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1860 116),(R Z5386 u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2745 113),Z6043,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,Z7297,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7413,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4759 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,Z5413,Z1932,Z1932⟩,⟨Z2806,(R Z6128 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3874,Z7764,(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R (R Z4943 u76 76) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,Z5562,Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z6540,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4138,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1369,(R (R Z5033 u76 76) u120 120),Z1369,Z1369⟩,⟨Z2354,Z5763,Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z6820,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4590 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R Z5849 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z7012,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R Z7584 u94 94),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4809,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2009 104),Z5450,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6280,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3986,Z262,Z262⟩,⟨Z1236,(R Z4961 u76 76),Z1236,Z1236⟩,⟨(R u44 Z2244 44),Z5583,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u116 Z3106 116),Z6615,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4276,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1403 20),(R Z5050 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2370,Z5785,Z2370,Z2370⟩,⟨(R u127 Z3260 127),Z6847,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨(R (R Z1763 u102 102) u106 106),Z5313,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z5872 u120 120),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3496,(R Z7096 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7642 u94 94),(R u65 Z68 65)⟩,⟨(R Z1048 u17 17),(R Z4861 u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2090,(R Z5493 u106 106),Z2090,Z2090⟩,⟨(R u113 Z2956 113),Z6412,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4046,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u18 Z1293 18),(R (R Z4982 u76 76) u102 102),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2260 44),(R (R Z5635 u106 106) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3164 127),Z6716,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4346,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1471,Z5087,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5808 u102 102) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6917,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),Z4688,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,(R Z5356 u106 106),Z1817,Z1817⟩,⟨Z2700,Z5996,Z2700,Z2700⟩,⟨Z3575,Z7136,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R Z7708 u94 94),Z141⟩,⟨Z1086,Z4894,Z1086,Z1086⟩,⟨Z2135,Z5530,Z2135,Z2135⟩,⟨Z2998,Z6487,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z343 79),(R Z4098 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1318,(R Z5016 u76 76),Z1318,Z1318⟩,⟨Z2330,Z5694,Z2330,Z2330⟩,⟨Z3208,Z6766,Z3208,Z3208⟩⟩,⟨⟨(R u44 Z569 44),(R Z4458 u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1517,(R Z5129 u102 102),Z1517,Z1517⟩,⟨(R u113 Z2525 113),Z5831,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z6970,Z3378,Z3378⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4735 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1880,Z5393,Z1880,Z1880⟩,⟨Z2768,(R Z6059 u94 94),Z2768,Z2768⟩,⟨Z3635,Z7324,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7430,(R u65 Z21 65)⟩,⟨(R u20 (R u18 Z878 18) 20),Z4785,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1942,Z5417,Z1942,Z1942⟩,⟨(R u63 Z2815 63),Z6139,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,Z7806,(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),(R Z4947 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2191 44),(R Z5567 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3051 127),Z6556,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4164 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z5037 u76 76) u106 106),Z1376,Z1376⟩,⟨Z2358,(R Z5770 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z6827,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R Z4602 u102 102),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5171,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5853,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3456,Z7026,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3735,Z7589,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4816,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u104 Z2061 104),(R Z5473 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2914 49),Z6311,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z270,Z4002,Z270,Z270⟩,⟨(R Z1260 u17 17),(R Z4965 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u44 Z2248 44),(R Z5591 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u116 Z3115 116),Z6659,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z471,Z4290,Z471,Z471⟩,⟨(R u20 Z1414 20),(R (R Z5054 u76 76) u120 120),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2378,(R Z5790 u102 102),Z2378,Z2378⟩,⟨(R u63 Z3266 63),Z6862,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z712,(R Z4660 u106 106),Z712,Z712⟩,⟨Z1787,Z5328,Z1787,Z1787⟩,⟨(R u113 Z2633 113),Z5960,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z7108,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7651,(R u1 Z92 1)⟩,⟨Z1063,(R (R Z4869 u102 102) u106 106),Z1063,Z1063⟩,⟨Z2105,Z5508,Z2105,Z2105⟩,⟨Z2977,Z6448,Z2977,Z2977⟩⟩,⟨⟨Z300,(R Z4060 u76 76),Z300,Z300⟩,⟨(R u18 Z1297 18),(R Z4989 u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2264 44),(R Z5647 u120 120),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3177,Z6723,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨Z1493,Z5098,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5813 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z6922,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z738 15),(R Z4700 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u44 Z1827 44),Z5376,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2727 113),Z6015,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,Z7151,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3848,(R Z7728 u94 94),(R u20 Z160 20)⟩,⟨Z1096,(R Z4911 u76 76),Z1096,Z1096⟩,⟨(R u44 Z2140 44),Z5547,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3009,(R Z6495 u94 94),Z3009,Z3009⟩⟩,⟨⟨Z353,(R Z4106 u76 76),Z353,Z353⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5020 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2341,Z5704,Z2341,Z2341⟩,⟨Z3215,Z6778,Z3215,Z3215⟩⟩,⟨⟨(R u44 Z585 44),(R Z4478 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1522 u32 32),(R Z5150 u106 106),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2529 113),(R Z5835 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,(R Z6982 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z762 15),(R Z4741 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1896,(R Z5398 u106 106),Z1896,Z1896⟩,⟨Z2776,Z6069,Z2776,Z2776⟩,⟨Z3642,Z7341,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z7445,(R u65 Z25 65)⟩,⟨(R u20 Z922 20),Z4794,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1948 u40 40),(R Z5424 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),Z6168,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,Z7842,(R u65 Z233 65)⟩,⟨Z1171,(R Z4951 u76 76),Z1171,Z1171⟩,⟨Z2230,(R Z5571 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6568,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z429,Z4182,Z429,Z429⟩,⟨(R Z1389 u95 95),(R (R Z5041 u76 76) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2362,Z5774,Z2362,Z2362⟩,⟨(R u127 Z3249 127),(R Z6831 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,(R Z4616 u102 102),Z688,Z688⟩,⟨Z1734,(R Z5176 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2572 113),(R Z5860 u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R Z7057 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,Z7596,(R u1 Z42 1)⟩,⟨Z1023,Z4822,Z1023,Z1023⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5479 u102 102),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u49 Z2932 49),Z6336,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,(R Z4024 u106 106),Z275,Z275⟩,⟨Z1267,(R Z4971 u76 76),Z1267,Z1267⟩,⟨(R u44 Z2252 44),Z5616,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3128 63),Z6695,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z482,Z4306,Z482,Z482⟩,⟨(R u96 Z1433 96),Z5078,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z5796 u102 102) u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),Z6885,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4668 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1796,(R Z5333 u106 106),Z1796,Z1796⟩,⟨(R u116 Z2681 116),Z5979,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3539,Z7117,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,Z7684,(R u65 Z117 65)⟩,⟨Z1074,Z4877,Z1074,Z1074⟩,⟨Z2121,Z5515,Z2121,Z2121⟩,⟨Z2986,Z6456,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z309 15),(R Z4072 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1303 18),(R Z4998 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2300,Z5652,Z2300,Z2300⟩,⟨Z3195,Z6735,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z529 15),(R Z4410 u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5108 u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u104 Z2495 104),(R Z5818 u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3335,Z6934,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z743 79),Z4714,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1851 104),Z5381,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2738 113),Z6027,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3598,Z7169,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3859,Z7740,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1118 88),(R Z4917 u76 76),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2146,(R Z5551 u102 102),Z2146,Z2146⟩,⟨(R Z3015 u106 106),(R Z6519 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4112 u76 76) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R (R Z5024 u76 76) u102 102),Z1341,Z1341⟩,⟨Z2345,(R Z5755 u102 102),Z2345,Z2345⟩,⟨(R Z3225 u94 94),Z6791,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4502 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5157 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z5840 u106 106) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3405,(R Z6991 u94 94),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z786 79),(R Z4745 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u102 102),(R Z5402 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2788,Z6087,Z2788,Z2788⟩,⟨Z3649,(R Z7352 u94 94),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,Z7376,(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4750 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1929,(R Z5409 u120 120),Z1929,Z1929⟩,⟨(R (R Z2803 u102 102) u120 120),Z6123,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3866,Z7755,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),(R Z4938 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2151 44),(R Z5558 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3025 63),Z6535,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4126,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1363,(R (R Z5029 u76 76) u106 106),Z1363,Z1363⟩,⟨Z2351,(R Z5760 u102 102),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6817,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4568,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5163 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),(R Z5846 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z6999,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7577,(R u65 Z30 65)⟩,⟨Z961,Z4799,Z961,Z961⟩,⟨(R u104 Z2004 104),(R Z5436 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6263,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z247,(R Z3974 u76 76),Z247,Z247⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z4958 u76 76),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2240 u108 108),Z5580,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3093 u52 52),Z6595,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1396 20),(R Z5047 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2367,Z5779,Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z6840,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,Z4636,Z694,Z694⟩,⟨(R (R Z1760 u102 102) u106 106),Z5188,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2610 49),(R Z5869 u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7080,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7632,(R u65 Z63 65)⟩,⟨Z1038,(R Z4842 u106 106),Z1038,Z1038⟩,⟨Z2083,(R Z5490 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6408 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z290,(R Z4038 u120 120),Z290,Z290⟩,⟨Z1287,(R (R Z4976 u76 76) u120 120),Z1287,Z1287⟩,⟨(R u44 Z2257 44),(R Z5632 u106 106),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u127 Z3154 127),Z6712,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z502,(R Z4334 u102 102),Z502,Z502⟩,⟨Z1464,Z5084,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5801 u102 102) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6895,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4682 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1812,Z5339,Z1812,Z1812⟩,⟨(R u116 (R Z2697 u84 84) 116),Z5991,(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,⟨Z3561,Z7131,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R Z7695 u94 94),(R u65 Z129 65)⟩,⟨(R u18 Z1083 18),(R Z4888 u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z2131 u106 106),Z5522,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2991,Z6472,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4088 u76 76) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1308 18),(R Z5013 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2327,(R Z5689 u106 106),Z2327,Z2327⟩,⟨Z3201,Z6746,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),(R Z4444 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,(R Z5118 u102 102),Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z5824,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z6945,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),(R Z4726 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5387 u102 102) u120 120),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2753,Z6051,Z2753,Z2753⟩,⟨Z3620,Z7305,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3677,Z7422,(R (R u1 Z18 1) u17 17)⟩,⟨(R u20 (R u18 Z875 18) 20),Z4760,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1933,Z5414,Z1933,Z1933⟩,⟨(R u63 Z2808 63),Z6131,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,Z7765,(R u1 Z211 1)⟩,⟨(R u88 Z1156 88),(R Z4944 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,Z5564,Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z6547,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4142,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1370,(R Z5034 u76 76),Z1370,Z1370⟩,⟨Z2355,Z5764,Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6821,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4594 u102 102) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5167,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5850 u106 106) u120 120),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3452,Z7014,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3730,(R Z7586 u94 94),Z35⟩,⟨(R Z967 u84 84),(R Z4810 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5464 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6291,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z263,Z3990,Z263,Z263⟩,⟨Z1247,(R Z4962 u76 76),Z1247,Z1247⟩,⟨(R u44 Z2245 44),(R Z5584 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u116 Z3108 116),Z6616,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4278 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z5051 u76 76) u120 120),Z1404,Z1404⟩,⟨Z2371,(R Z5786 u120 120),Z2371,Z2371⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6854,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z706,Z4648,Z706,Z706⟩,⟨Z1765,(R Z5320 u106 106),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5955,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3508,Z7097,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z7643,(R u65 Z70 65)⟩,⟨Z1051,Z4862,Z1051,Z1051⟩,⟨Z2093,(R Z5503 u120 120),Z2093,Z2093⟩,⟨(R u113 Z2958 113),Z6415,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4050 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1294,(R (R Z4984 u76 76) u106 106),Z1294,Z1294⟩,⟨(R u44 Z2261 44),(R Z5637 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3165 127),Z6719,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4354,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1490,Z5088,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5810 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z734 15),Z4690,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1818,Z5359,Z1818,Z1818⟩,⟨(R u49 Z2706 49),Z5999,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3577,Z7144,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3832,(R Z7710 u94 94),(R u20 Z153 20)⟩,⟨(R u18 Z1093 18),(R Z4905 u76 76),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u44 Z2137 44),(R Z5542 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3002,Z6488,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),(R Z4100 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1324,(R Z5017 u76 76),Z1324,Z1324⟩,⟨Z2338,Z5698,Z2338,Z2338⟩,⟨Z3209,Z6767,Z3209,Z3209⟩⟩,⟨⟨(R u44 Z580 44),Z4462,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1518,Z5134,Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R Z5832 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R Z6971 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4736 u76 76),Z758,Z758⟩,⟨Z1892,(R Z5394 u120 120),Z1892,Z1892⟩,⟨Z2769,Z6063,Z2769,Z2769⟩,⟨Z3637,Z7330,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7432,(R u65 Z22 65)⟩,⟨(R u20 (R u18 Z879 18) 20),Z4789,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1943,Z5421,Z1943,Z1943⟩,⟨(R u63 Z2824 63),Z6147,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,Z7813,(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z4948 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2198 44),(R Z5568 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3056 127),Z6563,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4168,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5038 u76 76) u106 106),Z1381,Z1381⟩,⟨Z2359,(R (R Z5771 u106 106) u120 120),Z2359,Z2359⟩,⟨(R u63 Z3244 63),Z6828,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R Z4606 u102 102),Z671,Z671⟩,⟨Z1712,(R Z5172 u106 106),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z5857 u120 120),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3458,Z7032,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7591,(R u1 Z39 1)⟩,⟨(R u20 Z978 20),(R Z4817 u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2063 104),(R (R Z5474 u102 102) u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2917 49),Z6315,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z271,(R Z4014 u102 102),Z271,Z271⟩,⟨Z1262,(R Z4966 u76 76),Z1262,Z1262⟩,⟨(R u44 Z2249 44),Z5594,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3120 u108 108),Z6667,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z472,Z4294,Z472,Z472⟩,⟨(R u96 Z1421 96),(R (R Z5055 u76 76) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2384,(R Z5791 u102 102),Z2384,Z2384⟩,⟨(R u63 Z3267 63),Z6872,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,(R (R Z4662 u106 106) u120 120),Z715,Z715⟩,⟨Z1788,Z5330,Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z5967,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,Z7109,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,Z7676,(R u1 Z104 1)⟩,⟨Z1070,(R Z4871 u102 102),Z1070,Z1070⟩,⟨Z2107,Z5511,Z2107,Z2107⟩,⟨Z2978,(R Z6451 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z302 15),(R Z4062 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1298,(R Z4990 u76 76),Z1298,Z1298⟩,⟨(R u44 Z2265 44),Z5648,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3184,Z6729,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z518 15),Z4374,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5102,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2454,(R (R Z5814 u102 102) u120 120),Z2454,Z2454⟩,⟨Z3325,Z6924,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),Z4702,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u44 Z1833 44),Z5378,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2731 113),Z6016,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,Z7159,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3849,(R Z7729 u94 94),(R u20 Z161 20)⟩,⟨(R u88 Z1105 88),(R (R Z4912 u76 76) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2141,(R Z5548 u120 120),Z2141,Z2141⟩,⟨(R Z3012 u106 106),(R Z6499 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4108 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1338 u82 82),(R (R Z5021 u76 76) u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2342,(R Z5705 u120 120),Z2342,Z2342⟩,⟨Z3217,Z6781,Z3217,Z3217⟩⟩,⟨⟨Z586,(R Z4488 u106 106),Z586,Z586⟩,⟨Z1525,Z5151,Z1525,Z1525⟩,⟨(R u113 Z2530 113),Z5837,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z6984 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4742 u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R Z5399 u106 106),Z1897,Z1897⟩,⟨Z2777,Z6071,Z2777,Z2777⟩,⟨Z3644,Z7342,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,Z7451,(R u65 Z26 65)⟩,⟨(R u20 Z923 20),Z4795,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1950 u40 40),Z5427,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2849 127),Z6243,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,Z7851,(R u65 Z237 65)⟩,⟨(R Z1181 u95 95),(R Z4952 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2231,Z5573,Z2231,Z2231⟩,⟨(R u127 Z3063 127),Z6571,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1390 u95 95),(R Z5043 u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2363,Z5775,Z2363,Z2363⟩,⟨(R u127 Z3250 127),(R Z6833 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R Z4618 u102 102),Z689,Z689⟩,⟨Z1735,(R Z5177 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2573 113),Z5862,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,Z7058,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3749,Z7604,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1025,(R Z4823 u120 120),Z1025,Z1025⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5481 u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6343,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z276,Z4026,Z276,Z276⟩,⟨Z1282,(R (R Z4972 u76 76) u106 106),Z1282,Z1282⟩,⟨(R u44 Z2253 44),(R (R Z5618 u102 102) u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u63 Z3140 63),Z6696,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z483,Z4310,Z483,Z483⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5079 u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2397 u106 106),(R (R Z5797 u102 102) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3291 127),Z6889,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4672 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1799,Z5334,Z1799,Z1799⟩,⟨(R u116 Z2687 116),Z5980,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3540,(R Z7118 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,Z7687,(R u65 Z118 65)⟩,⟨Z1075,(R Z4883 u106 106),Z1075,Z1075⟩,⟨Z2122,Z5517,Z2122,Z2122⟩,⟨Z2987,Z6459,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z317 15),(R Z4074 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1304,(R (R Z4999 u76 76) u120 120),Z1304,Z1304⟩,⟨Z2316,Z5666,Z2316,Z2316⟩,⟨Z3196,Z6736,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),Z4415,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1499 u95 95),Z5111,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2503 u108 108),(R Z5819 u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3341,(R Z6935 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z744 79),Z4716,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 Z1854 116),(R Z5382 u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2739 113),Z6028,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,Z7172,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3860,Z7742,(R Z189 u76 76)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4918 u76 76) u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u44 Z2147 44),(R (R Z5552 u102 102) u106 106),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3016 u106 106),(R Z6520 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4114 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,(R (R Z5025 u76 76) u102 102),Z1343,Z1343⟩,⟨Z2347,(R Z5756 u102 102),Z2347,Z2347⟩,⟨(R Z3226 u94 94),Z6806,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),Z4506,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5158 u102 102) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5841 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z6992,Z3412,Z3412⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4746 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1919 u102 102),Z5404,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2797,Z6088,Z2797,Z2797⟩,⟨Z3651,Z7354,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7387,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4752,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,Z5411,Z1930,Z1930⟩,⟨(R Z2804 u102 102),Z6124,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z194,Z3868,Z7757,Z194⟩,⟨(R Z1151 u24 24),(R Z4939 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2152 44),(R Z5559 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3031 63),Z6536,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4130,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1364,(R Z5031 u76 76),Z1364,Z1364⟩,⟨Z2352,(R Z5761 u106 106),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z6818 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4574,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5164 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z5847 u106 106) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3436,Z7000,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7578 u94 94),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z4804 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2006 104),Z5439,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6271,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z251,(R Z3976 u76 76),Z251,Z251⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R Z4959 u76 76) u106 106),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2241,(R Z5581 u120 120),Z2241,Z2241⟩,⟨(R u116 Z3099 116),Z6599,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,(R (R Z5048 u76 76) u120 120),Z1397,Z1397⟩,⟨Z2368,(R Z5783 u120 120),Z2368,Z2368⟩,⟨(R u127 Z3257 127),Z6842,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R Z4638 u120 120),Z695,Z695⟩,⟨(R Z1761 u102 102),Z5189,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2619 u52 52),(R Z5870 u120 120),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3493,Z7081,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7639 u94 94),(R u65 Z65 65)⟩,⟨(R Z1045 u17 17),(R Z4859 u102 102),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2084,(R (R Z5491 u106 106) u120 120),Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6409,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z294,Z4042,Z294,Z294⟩,⟨Z1288,(R Z4977 u76 76),Z1288,Z1288⟩,⟨(R u44 Z2258 44),(R Z5633 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3162 127),Z6713,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4342 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1465,(R Z5085 u120 120),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5803 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6899,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4684 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1814,(R Z5345 u106 106),Z1814,Z1814⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u120 120),Z5992,(R (R u116 (R Z2698 u84 84) 116) u120 120),(R (R u116 (R Z2698 u84 84) 116) u120 120)⟩,⟨Z3566,Z7133,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R Z7696 u94 94),(R u65 Z130 65)⟩,⟨Z1084,Z4890,Z1084,Z1084⟩,⟨(R Z2133 u106 106),(R Z5523 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,Z6479,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),(R Z4092 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1311,(R (R Z5014 u76 76) u106 106),Z1311,Z1311⟩,⟨Z2328,(R (R Z5690 u106 106) u120 120),Z2328,Z2328⟩,⟨Z3202,Z6747,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z557 79),Z4450,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,(R Z5120 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z5828,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z6960 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4732,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5388 u102 102),Z1871,Z1871⟩,⟨Z2765,Z6055,Z2765,Z2765⟩,⟨Z3632,(R Z7321 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R Z7423 u94 94),(R u65 Z19 65)⟩,⟨(R u20 (R u18 Z876 18) 20),(R Z4761 u106 106),(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨Z1934,(R Z5415 u120 120),Z1934,Z1934⟩,⟨(R u63 Z2811 63),Z6132,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3877,Z7768,(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R (R Z4945 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,Z5565,Z2156,Z2156⟩,⟨(R u127 Z3049 127),Z6548,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4150,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1371,(R Z5035 u76 76),Z1371,Z1371⟩,⟨Z2356,(R Z5768 u106 106),Z2356,Z2356⟩,⟨(R u63 Z3238 63),Z6823,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4596 u102 102) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z5851 u106 106) u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,Z7015,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R Z7587 u94 94),(R u1 Z36 1)⟩,⟨Z969,Z4811,Z969,Z969⟩,⟨(R u104 Z2013 104),(R Z5466 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6292,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z267,Z3994,Z267,Z267⟩,⟨Z1248,(R (R Z4963 u76 76) u120 120),Z1248,Z1248⟩,⟨(R u44 Z2246 44),(R Z5585 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3110,Z6623,Z3110,Z3110⟩⟩,⟨⟨Z459,Z4282,Z459,Z459⟩,⟨(R u20 Z1408 20),(R Z5052 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2372,Z5788,Z2372,Z2372⟩,⟨Z3264,Z6855,Z3264,Z3264⟩⟩,⟨⟨Z708,(R Z4652 u106 106),Z708,Z708⟩,⟨Z1770,Z5323,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5956,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3510,Z7106,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3765,Z7646,(R Z87 u82 82)⟩,⟨Z1057,Z4863,Z1057,Z1057⟩,⟨Z2102,Z5504,Z2102,Z2102⟩,⟨Z2961,Z6419,Z2961,Z2961⟩⟩,⟨⟨(R Z298 u102 102),(R Z4052 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1295,(R Z4985 u76 76),Z1295,Z1295⟩,⟨(R u44 Z2262 44),Z5639,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3166 127),(R Z6720 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4362,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1491,(R Z5093 u102 102),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5811 u102 102) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),Z4692,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1820 44),(R Z5373 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2707 49),Z6007,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,Z7146,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3842,(R Z7711 u94 94),(R u20 Z158 20)⟩,⟨(R u18 Z1094 18),(R Z4906 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u44 Z2138 44),(R Z5544 u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3004,Z6491,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),(R Z4102 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1330,(R (R Z5018 u76 76) u120 120),Z1330,Z1330⟩,⟨Z2339,(R Z5702 u120 120),Z2339,Z2339⟩,⟨Z3211,(R Z6768 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u44 Z581 44),Z4464,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1519,(R Z5148 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z5833,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,Z6978,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R Z4737 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1893,Z5395,Z1893,Z1893⟩,⟨Z2773,Z6064,Z2773,Z2773⟩,⟨Z3639,Z7331,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z7434 u94 94),(R u65 Z23 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4790 u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1944,(R Z5422 u102 102),Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6155,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7817,(R u65 Z227 65)⟩,⟨Z1167,(R (R Z4949 u76 76) u120 120),Z1167,Z1167⟩,⟨Z2215,(R (R Z5569 u106 106) u120 120),Z2215,Z2215⟩,⟨(R u127 Z3057 127),Z6564,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4174,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1383,Z1383⟩,⟨Z2360,(R Z5772 u106 106),Z2360,Z2360⟩,⟨(R u63 Z3247 63),(R Z6829 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z679,(R (R Z4610 u102 102) u120 120),Z679,Z679⟩,⟨Z1723,(R Z5174 u106 106),Z1723,Z1723⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5858,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3460,Z7036,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,Z7593,(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4818,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u104 Z2065 104),(R Z5477 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2920 49),Z6319,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z272,Z4018,Z272,Z272⟩,⟨Z1264,(R Z4969 u76 76),Z1264,Z1264⟩,⟨(R u44 Z2250 44),(R Z5610 u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3124,Z6668,Z3124,Z3124⟩⟩,⟨⟨Z475,Z4298,Z475,Z475⟩,⟨Z1424,(R Z5056 u76 76),Z1424,Z1424⟩,⟨Z2390,(R Z5792 u102 102),Z2390,Z2390⟩,⟨(R u63 Z3269 63),Z6873,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4663 u106 106) u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1789,(R Z5331 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z5968,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7114,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,Z7677,(R u65 Z115 65)⟩,⟨Z1071,(R Z4872 u102 102),Z1071,Z1071⟩,⟨Z2108,(R Z5512 u102 102),Z2108,Z2108⟩,⟨Z2981,(R Z6452 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z305 15),(R Z4066 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u18 Z1299 18),(R (R Z4993 u76 76) u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2266 44),Z5649,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3192,Z6732,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z519 15),(R Z4394 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5105,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2478 u40 40),(R Z5816 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3326,Z6930,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4704,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1845 104),(R Z5379 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2732 113),Z6023,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3593,Z7161,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z7733,Z163⟩,⟨(R u88 Z1106 88),(R (R Z4914 u76 76) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2144,Z5549,Z2144,Z2144⟩,⟨Z3013,(R Z6503 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4110 u76 76) u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5022 u76 76) u102 102) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2343,(R Z5753 u102 102),Z2343,Z2343⟩,⟨Z3220,(R Z6782 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨(R Z1526 u32 32),Z5152,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2531 113),(R Z5838 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z6988 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z765 15),(R Z4743 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,(R (R Z5400 u106 106) u120 120),Z1911,Z1911⟩,⟨Z2778,Z6072,Z2778,Z2778⟩,⟨Z3645,(R Z7343 u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,Z7484,(R u65 Z27 65)⟩,⟨(R u20 Z925 20),(R Z4796 u120 120),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1977,(R Z5428 u120 120),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z6252 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z4953 u76 76),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R Z2236 u108 108),(R Z5574 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,Z6579,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z437 65),Z4186,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1392 u95 95),(R (R Z5044 u76 76) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2364,(R Z5776 u120 120),Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R Z6835 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,(R Z4624 u106 106),Z690,Z690⟩,⟨Z1736,Z5179,Z1736,Z1736⟩,⟨(R u113 Z2575 113),(R Z5863 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,Z7067,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7611,(R u1 Z44 1)⟩,⟨Z1031,Z4824,Z1031,Z1031⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z5486,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u113 Z2943 113),Z6347,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z281,Z4028,Z281,Z281⟩,⟨Z1283,(R Z4973 u76 76),Z1283,Z1283⟩,⟨(R u44 Z2254 44),(R Z5621 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3151 127),Z6699,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z484,Z4314,Z484,Z484⟩,⟨Z1447,Z5080,Z1447,Z1447⟩,⟨(R Z2398 u102 102),(R (R Z5798 u102 102) u106 106),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3293 127),(R Z6890 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4676,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1800,Z5336,Z1800,Z1800⟩,⟨(R (R u116 Z2694 116) u120 120),Z5983,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,⟨Z3542,(R Z7126 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7689 u94 94),(R u65 Z126 65)⟩,⟨Z1076,(R Z4885 u106 106),Z1076,Z1076⟩,⟨Z2125,(R Z5518 u120 120),Z2125,Z2125⟩,⟨Z2988,Z6460,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z320 15),(R Z4076 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1305 18),(R Z5000 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2318,(R Z5676 u102 102),Z2318,Z2318⟩,⟨Z3197,(R Z6737 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4418,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1505,(R Z5112 u120 120),Z1505,Z1505⟩,⟨(R u49 Z2509 49),(R (R Z5820 u106 106) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,Z6936,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z4718,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R Z5383 u102 102) u106 106),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u113 Z2743 113),Z6031,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3603,Z7294,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3861,Z7744,(R Z190 u84 84)⟩,⟨Z1129,(R Z4919 u76 76),Z1129,Z1129⟩,⟨(R u44 Z2148 44),(R Z5555 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3017 u106 106),(R Z6527 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4116 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1356,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1356,Z1356⟩,⟨Z2348,(R Z5757 u102 102),Z2348,Z2348⟩,⟨(R Z3227 u94 94),(R Z6807 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4510,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5159 u102 102),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2535 113),(R Z5842 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z6993,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),(R Z4747 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),(R Z5405 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6095,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3661,Z7360,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31590 ok31590)
