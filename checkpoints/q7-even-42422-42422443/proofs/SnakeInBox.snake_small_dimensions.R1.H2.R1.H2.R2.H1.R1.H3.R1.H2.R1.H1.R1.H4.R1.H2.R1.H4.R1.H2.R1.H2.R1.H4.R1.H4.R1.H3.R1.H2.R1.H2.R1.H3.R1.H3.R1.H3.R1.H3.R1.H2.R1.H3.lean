import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s16904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105012487651336) (lf 57349) (lf 57349)) (node (lf 565315) (lf 936823494652952584) (lf 565315) (lf 565315)) (lf 16577781943) (lf 123158389915744)) (node (node (lf 12282159251) (lf 1004418176765280294) (lf 12282159251) (lf 12282159251)) (node (lf 1843409) (lf 891803990382575654) (lf 1843409) (lf 1843409)) (lf 2056431) (lf 138549740404752)) (node (node (lf 417827) (lf 1044940128856637490) (lf 417827) (lf 417827)) (node (lf 15101305051) (lf 120952453627952) (lf 15101305051) (lf 15101305051)) (lf 3359031) (lf 1117005965339246616)) (node (node (lf 1387172460931514418) (lf 1004423676739420234) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 9076870068535266164902) (lf 111055641018428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309933) (lf 1135024765116842070))) (node (node (node (lf 4764803079) (lf 1044909887320743944) (lf 4764803079) (lf 4764803079)) (node (lf 12027736550504384708614) (lf 936830091722620948) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1153058410315186360) (lf 927848738104918074)) (node (node (lf 6107144219) (lf 12818513962) (lf 6107144219) (lf 6107144219)) (node (lf 8929206034056095482002) (lf 5905973290) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658034753) (lf 1135012667535654928)) (node (node (lf 1035927981531660455) (lf 122607895248952) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1827023) (lf 120953527566384) (lf 1827023) (lf 1827023)) (lf 3293509) (lf 136350717116444)) (node (node (lf 66524816023607) (lf 122609640243282) (lf 66524816023607) (lf 66524816023607)) (node (lf 909391) (lf 127550597431356) (lf 909391) (lf 909391)) (lf 3375485) (lf 7896071250339426730030))) (node (node (node (lf 5033517067) (lf 828743701672427540) (lf 5033517067) (lf 5033517067)) (node (lf 15570960520) (lf 936830091722719252) (lf 15570960520) (lf 15570960520)) (lf 68727732084845) (lf 1117015865977405536)) (node (node (lf 778263) (lf 122608834625584) (lf 778263) (lf 778263)) (node (lf 103367511432038939215151126) (lf 127550597431338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529) (lf 105557411463192)) (node (node (lf 10994736881380117200906) (lf 122610311200828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1892581) (lf 909824987169898546) (lf 1892581) (lf 1892581)) (lf 3408215) (lf 963883575726948380)) (node (node (lf 33539064487979) (lf 127558314983528) (lf 33539064487979) (lf 33539064487979)) (node (lf 13577380159482652917808) (lf 1099005860212703320) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 107214866432016) (lf 9298167921729048674362))) (node (node (node (lf 5570453523) (lf 81371108990996) (lf 5570453523) (lf 5570453523)) (node (lf 44535523139655) (lf 1098959680724369428) (lf 44535523139655) (lf 44535523139655)) (lf 140754468896988) (lf 102258473926672)) (node (node (lf 8191210140627507527822) (lf 14966161456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51133398278219) (lf 1044936275599491120) (lf 51133398278219) (lf 51133398278219)) (lf 3440927) (lf 864786790262095896)) (node (node (lf 133603213598867) (lf 127558314950724) (lf 133603213598867) (lf 133603213598867)) (node (lf 7315693637) (lf 936849882932084792) (lf 7315693637) (lf 7315693637)) (lf 3375457) (lf 1008908582387449914)) (node (node (lf 516155) (lf 801715503818473480) (lf 516155) (lf 516155)) (lf 16980549875) (lf 136352529055768) (lf 9298140911126400680014)))) (node (node (node (node (lf 90119) (lf 828737104602660872) (lf 90119) (lf 90119)) (node (lf 1630403) (lf 74774039003144) (lf 1630403) (lf 1630403)) (lf 66528306077753) (lf 927848737299611694)) (node (node (lf 14429905047) (lf 1044926379995160614) (lf 14429905047) (lf 14429905047)) (node (lf 12470404365078690807826) (lf 91266713354278) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2023647) (lf 963865983540641808)) (node (node (lf 30239724199943) (lf 1099000916571226162) (lf 30239724199943) (lf 30239724199943)) (node (lf 16980353243) (lf 108858899480624) (lf 16980353243) (lf 16980353243)) (lf 3350935) (lf 1135024762163740696)) (node (node (lf 93696104730989123407855638) (lf 945870277333106768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15638257833) (lf 990900775847247932) (lf 15638257833) (lf 15638257833)) (lf 3482023) (lf 1135030262674980960))) (node (node (node (lf 11208302727) (lf 1098983321566609416) (lf 11208302727) (lf 11208302727)) (node (lf 13893165191) (lf 1098959680723877908) (lf 13893165191) (lf 13893165191)) (lf 8389615675) (lf 963877535526600768)) (node (node (lf 51131384569877) (lf 14966161450) (lf 51131384569877) (lf 51131384569877)) (node (lf 16443482261) (lf 97862440861738) (lf 16443482261) (lf 16443482261)) (lf 17249050873) (lf 1135020364117164048)) (node (node (lf 12416524455) (lf 1044957721445335096) (lf 12416524455) (lf 12416524455)) (node (lf 106390194929471084095471648) (lf 134148204101680) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227975) (lf 1008901980485435420)) (node (node (lf 8120639513) (lf 127558314950744) (lf 8120639513) (lf 8120639513)) (node (lf 16040943791) (lf 1044949469739221060) (lf 16040943791) (lf 16040943791)) (lf 3506557) (lf 8265105211006091182126))) (node (node (node (lf 5301723147) (lf 81370236354580) (lf 5301723147) (lf 5301723147)) (node (lf 12175256455500754599946) (lf 1098959680723976212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 68727329366077) (lf 95660598820880)) (node (node (lf 1319055) (lf 115461539381296) (lf 1319055) (lf 1319055)) (node (lf 1108007568553951382) (lf 936846584397054000) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277077) (lf 136347495137304)) (node (node (lf 91277957943850287122137102) (lf 14966161468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925351) (lf 1044932977333436466) (lf 1925351) (lf 1925351)) (lf 3178841) (lf 1008923970718318620)) (node (node (lf 1126004372998078618) (lf 134153237332076) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7718199347) (lf 119859854393360) (lf 8043744292016778559552))) (node (node (node (lf 14161191059) (lf 105014500917286) (lf 14161191059) (lf 14161191059)) (node (lf 8781650092566125297862) (lf 91264028901414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1007735) (lf 123151744991248)) (node (node (lf 4362346525) (lf 860288695843356722) (lf 4362346525) (lf 4362346525)) (node (lf 120410684874907) (lf 111055640952880) (lf 120410684874907) (lf 120410684874907)) (lf 3162407) (lf 1135002771930857496)) (node (node (lf 133053390676114) (lf 134153237332036) (lf 133053390676114) (lf 133053390676114)) (node (lf 2007269) (lf 8117504242315940200504) (lf 2007269) (lf 2007269)) (lf 3490145) (lf 981890283158061120)) (node (node (lf 1564859) (lf 74772696662024) (lf 1564859) (lf 1564859)) (lf 1135043461982863588) (lf 13087604764) (lf 9150566962934502342742)))) (node (node (node (node (lf 1597575) (lf 122604673794056) (lf 1597575) (lf 1597575)) (node (lf 178125514752004) (lf 747678906030800916) (lf 178125514752004) (lf 178125514752004)) (lf 113643749955258445950943288) (lf 1135014320159031342)) (node (node (lf 48929945329673) (lf 1098983323579875366) (lf 48929945329673) (lf 48929945329673)) (node (lf 14698602707) (lf 8560280133385698639910) (lf 14698602707) (lf 14698602707)) (lf 9445859000902036996286) (lf 864791188308672528)) (node (node (lf 100617059377319) (lf 122607895085112) (lf 100617059377319) (lf 100617059377319)) (node (lf 1826911) (lf 114356457701424) (lf 1826911) (lf 1826911)) (lf 3473729) (lf 1117015860944044056)) (node (node (lf 9076653869361651925158) (lf 1044949469739343952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117020816129425576) (lf 1044949469739221052) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3252619) (lf 8264961095818015064110))) (node (node (node (lf 1122313) (lf 747678908379611156) (lf 1122313) (lf 1122313)) (node (lf 8486466157489704943750) (lf 828743699323617300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980599003) (lf 1135014321366990912)) (node (node (lf 10478164998020239958042) (lf 122607492284464) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 134155184259220) (lf 936849882931986474) (lf 134155184259220) (lf 134155184259220)) (lf 17249018049) (lf 1008926169741606928)) (node (node (lf 128105521160359) (lf 1098983324787834936) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153045214564941984) (lf 9002839868166017318962) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244363) (lf 1135007169977434140)) (node (node (lf 136901614297257) (lf 134153237332056) (lf 136901614297257) (lf 136901614297257)) (node (lf 1076488969238724782) (lf 134148203937860) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3441023) (lf 9150593962542034059310))) (node (node (node (lf 13892706439) (lf 1004417076045676564) (lf 13892706439) (lf 13892706439)) (node (lf 15772278987) (lf 8560226080294565445652) (lf 15772278987) (lf 15772278987)) (lf 114852675792889672658288700) (lf 113254932348944)) (node (node (lf 1269903) (lf 14965997616) (lf 1269903) (lf 1269903)) (node (lf 53332287348761) (lf 1098976173398310960) (lf 53332287348761) (lf 53332287348761)) (lf 3490073) (lf 113260972589080)) (node (node (lf 1071961176664227982) (lf 111057050353732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925315) (lf 909828284765143096) (lf 1925315) (lf 1925315)) (lf 3359067) (lf 1135030259721961500)) (node (node (lf 4094124061) (lf 6789068426640514777096) (lf 4094124061) (lf 4094124061)) (lf 16577880243) (lf 13086457880) (lf 9150593972437638709312))) (node (node (node (lf 1220629) (lf 860288695038050342) (lf 1220629) (lf 1220629)) (node (lf 8781650092016033906830) (lf 801731999043043366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 909407) (lf 100066832859152)) (node (node (lf 6509830169) (lf 105015306387506) (lf 6509830169) (lf 6509830169)) (node (lf 9224371956933029609626) (lf 120952453562416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162411) (lf 1008908577555300376)) (node (node (lf 7852204083) (lf 1004423676470984774) (lf 7852204083) (lf 7852204083)) (node (lf 7047274535) (lf 990893079266000952) (lf 7047274535) (lf 7047274535)) (lf 3195235) (lf 963883581229940814)) (node (node (lf 35738222010417) (lf 828737102253850632) (lf 35738222010417) (lf 35738222010417)) (lf 7986667575) (lf 117660831105052) (lf 9298276025712291807322)))) (node (node (node (node (lf 4630585349) (lf 909801897895477256) (lf 4630585349) (lf 4630585349)) (node (lf 1630279) (lf 801722100888240148) (lf 1630279) (lf 1630279)) (lf 136905641238713) (lf 963877534855512118)) (node (node (lf 84626873552489231146975240) (lf 105015306240042) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 14698569875) (lf 4026925098) (lf 14698569875) (lf 14698569875)) (lf 8658067553) (lf 927847081589604368)) (node (node (lf 127005875314855) (lf 936849883938816056) (lf 127005875314855) (lf 127005875314855)) (node (lf 778319) (lf 127550328864816) (lf 778319) (lf 778319)) (lf 3178821) (lf 105564391079964)) (node (node (lf 1515577) (lf 1098992666073096272) (lf 1515577) (lf 1515577)) (node (lf 16040943819) (lf 120952453791804) (lf 16040943819) (lf 16040943819)) (lf 3506553) (lf 8043618181331607306286))) (node (node (node (lf 1188963496839159812) (lf 860285395295158292) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15638077577) (lf 7748461254658811691028) (lf 15638077577) (lf 15638077577)) (lf 16846250203) (lf 981902379597906006)) (node (node (lf 778273) (lf 14965768240) (lf 778273) (lf 778273)) (node (lf 65426915254355) (lf 127550328700970) (lf 65426915254355) (lf 65426915254355)) (lf 3219847) (lf 1135043453861691408)) (node (node (lf 15637749897) (lf 122608834625596) (lf 15637749897) (lf 15637749897)) (node (lf 942181) (lf 1098976173398392882) (lf 942181) (lf 942181)) (lf 3162451) (lf 1116994970222805020)) (node (node (lf 136352328261814) (lf 1098999268176199772) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047094321) (lf 114356457766992) (lf 7047094321) (lf 7047094321)) (lf 13086457872) (lf 8265069186607118663734))) (node (node (node (lf 10035389090458612408334) (lf 1044940126843371540) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1712331) (lf 81371108933652) (lf 1712331) (lf 1712331)) (lf 140754468946164) (lf 138546786795536)) (node (node (lf 1564823) (lf 127550328922160) (lf 1564823) (lf 1564823)) (node (lf 1549291054346977304) (lf 909828284765110320) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3490077) (lf 136350717116440)) (node (node (lf 1466419) (lf 120952655151172) (lf 1466419) (lf 1466419)) (node (lf 7315726437) (lf 990893079265771576) (lf 7315726437) (lf 7315726437)) (lf 3178845) (lf 864786797241565230)) (node (node (lf 8389140541) (lf 747672308155727880) (lf 8389140541) (lf 8389140541)) (lf 2007157) (lf 107215269134360) (lf 9150548944137946316878))) (node (node (node (lf 1237015) (lf 122606687125542) (lf 1237015) (lf 1237015)) (node (lf 6510223377) (lf 828753594928267302) (lf 6510223377) (lf 6510223377)) (lf 2105583) (lf 117659019165712)) (node (node (lf 15101075617) (lf 105015306551346) (lf 15101075617) (lf 15101075617)) (node (lf 53332555816989) (lf 111055641018416) (lf 53332555816989) (lf 53332555816989)) (lf 3326251) (lf 1116998268757737496)) (node (node (lf 4094107669) (lf 1098987168514957382) (lf 4094107669) (lf 4094107669)) (node (lf 15638257831) (lf 9003002001051137835064) (lf 15638257831) (lf 15638257831)) (lf 3211625) (lf 1135020367070330958)) (node (node (lf 106115624272032) (lf 8117396129536604045320) (lf 106115624272032) (lf 106115624272032)) (lf 16712130743) (lf 107214062026798) (lf 1004384089891045384))))) (node (node (node (node (node (lf 90117) (lf 74773166424072) (lf 90117) (lf 90117)) (node (lf 581699) (lf 74772696760328) (lf 581699) (lf 581699)) (lf 16577650871) (lf 136352529449080)) (node (node (lf 14429642899) (lf 122606687289382) (lf 14429642899) (lf 14429642899)) (node (lf 1728595) (lf 936839987327369254) (lf 1728595) (lf 1728595)) (lf 2056415) (lf 819750793317302288)) (node (node (lf 1876137) (lf 1044957721042681906) (lf 1876137) (lf 1876137)) (node (lf 15101305051) (lf 127550328700976) (lf 15101305051) (lf 15101305051)) (lf 3424567) (lf 1135020364117164056)) (node (node (lf 1387172460931514388) (lf 1044957722653294666) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 1908841) (lf 114354578554940) (lf 1908841) (lf 1908841)) (lf 3285391) (lf 1008926174573494362))) (node (node (node (lf 4765048839) (lf 1044957718224109576) (lf 4765048839) (lf 4765048839)) (node (lf 98531217821735768159698950) (lf 81369766428692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1153058410180968632) (lf 981891933633462330)) (node (node (lf 12550627475) (lf 122610311200810) (lf 12550627475) (lf 12550627475)) (node (lf 16443482323) (lf 120952453464106) (lf 16443482323) (lf 16443482323)) (lf 1056865) (lf 963883575726948368)) (node (node (lf 1035923583082487942) (lf 1004423675531460664) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1843297) (lf 1098999263142838320) (lf 1843297) (lf 1843297)) (lf 3342661) (lf 819750793317302300)) (node (node (lf 66524279136281) (lf 1099000918718709842) (lf 66524279136281) (lf 66524279136281)) (node (lf 909359) (lf 1099005860212703292) (lf 909359) (lf 909359)) (lf 3391869) (lf 8265006131814288850990))) (node (node (node (lf 1171471) (lf 1004403881905946644) (lf 1171471) (lf 1171471)) (node (lf 1663051) (lf 81369766526996) (lf 1663051) (lf 1663051)) (lf 68727732019293) (lf 1135030264486920288)) (node (node (lf 86441664369572614215221262) (lf 111063492804656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 103367511432038939215052822) (lf 828760191729549360) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293449) (lf 117653515763736)) (node (node (lf 1433647) (lf 127556167467068) (lf 1433647) (lf 1433647)) (node (lf 1925349) (lf 9002947954557074407474) (lf 1925349) (lf 1925349)) (lf 3424599) (lf 981897974504865820)) (node (node (lf 94905178124558541550665754) (lf 1099005865245966440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990771) (lf 134148204101720) (lf 1990771) (lf 1990771)) (lf 107215269134352) (lf 9298276008120105762874))) (node (node (node (lf 10134659219) (lf 122605479493652) (lf 10134659219) (lf 10134659219)) (node (lf 61028197556239) (lf 91262686674982) (lf 61028197556239) (lf 61028197556239)) (lf 1056891) (lf 105557411463184)) (node (node (lf 1318945) (lf 134153237332016) (lf 1318945) (lf 1318945)) (node (lf 104576584825608357357961242) (lf 101162317971504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473695) (lf 963865983540641816)) (node (node (lf 102266796662930) (lf 12818677828) (lf 102266796662930) (lf 102266796662930)) (node (lf 7852564549) (lf 101160975892536) (lf 7852564549) (lf 7852564549)) (lf 3408225) (lf 1116994973444538426)) (node (node (lf 516151) (lf 828737101985349640) (lf 516151) (lf 516151)) (lf 16980582645) (lf 138546786885656) (lf 9150593980134220103758)))) (node (node (node (node (lf 155655) (lf 1004403881100640264) (lf 155655) (lf 155655)) (node (lf 1663171) (lf 936823495189987336) (lf 1663171) (lf 1663171)) (lf 66528305946681) (lf 963877534318641198)) (node (node (lf 13745439023113) (lf 1044957720237375526) (lf 13745439023113) (lf 13745439023113)) (node (lf 12470512451469747699730) (lf 1044926379994939430) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2023615) (lf 1008901980485435408)) (node (node (lf 10847144912193109418018) (lf 105015708975160) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1843421) (lf 1044946171204288560) (lf 1843421) (lf 1843421)) (lf 3375425) (lf 1008926169741606936)) (node (node (lf 93696104730989123407757334) (lf 114355585351760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16712016101) (lf 108858899480636) (lf 16712016101) (lf 16712016101)) (lf 3506545) (lf 1135043456814514296))) (node (node (node (lf 13355786375) (lf 1098953083654496264) (lf 13355786375) (lf 13355786375)) (node (lf 15503909063) (lf 6789203541226405904404) (lf 15503909063) (lf 15503909063)) (lf 8255135803) (lf 981891934036115520)) (node (node (lf 10478020867438799962132) (lf 134153237332010) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16376365266) (lf 1044932977064558634) (lf 16376365266) (lf 16376365266)) (lf 17249050849) (lf 981902372551442448)) (node (node (lf 11342766217) (lf 105015709368376) (lf 11342766217) (lf 11342766217)) (node (lf 106390194929471083827036192) (lf 828760191998033970) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3260743) (lf 1116988373152940060)) (node (node (lf 66524816023577) (lf 12818677848) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911055) (lf 114356457701444) (lf 16040911055) (lf 16040911055)) (lf 3539325) (lf 9150548926545760272430))) (node (node (node (lf 5301723143) (lf 122605479165972) (lf 5301723143) (lf 5301723143)) (node (lf 12175328513094792527882) (lf 936830091722784788) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727329235005) (lf 100059182202896)) (node (node (lf 1564833) (lf 122609640030256) (lf 1564833) (lf 1564833)) (node (lf 1108007568553853078) (lf 97862440861744) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326229) (lf 138546786828312)) (node (node (lf 104465350049934) (lf 134153237332028) (lf 104465350049934) (lf 104465350049934)) (node (lf 1990887) (lf 9003056040948131495986) (lf 1990887) (lf 1990887)) (lf 3211609) (lf 1008926169741606940)) (node (node (lf 137451705688218) (lf 134148204101727) (lf 137451705688218) (lf 137451705688218)) (lf 16846332147) (lf 123158389325840) (lf 8265105220901695832128))) (node (node (node (lf 12013756563) (lf 122606686961702) (lf 12013756563) (lf 12013756563)) (node (lf 8191291231262545068174) (lf 936839987327270950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1007711) (lf 136347495137296)) (node (node (lf 6509830173) (lf 1004403883919212594) (lf 6509830173) (lf 6509830173)) (node (lf 9224371956933029675210) (lf 114354578489392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559) (lf 864791188308672536)) (node (node (lf 1089973376620322962) (lf 134148203995204) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1892455) (lf 8560226100085774745656) (lf 1892455) (lf 1892455)) (lf 3514795) (lf 1008911880922333248)) (node (node (lf 1564855) (lf 990866690986606600) (lf 1564855) (lf 1564855)) (lf 2023543) (lf 107214597963804) (lf 9298140915524447191126)))) (node (node (node (node (lf 1597587) (lf 74773166587912) (lf 1597587) (lf 1597587)) (node (lf 1459221259480481796) (lf 81367082024980) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 113643749955258445950812216) (lf 878304194132918326)) (node (node (lf 48932092846101) (lf 1099000915765919782) (lf 48932092846101) (lf 48932092846101)) (node (lf 16309215443) (lf 1098969576329019430) (lf 16309215443) (lf 16309215443)) (lf 2105473) (lf 1116992771199516688)) (node (node (lf 96218610196615) (lf 891813887665029176) (lf 96218610196615) (lf 96218610196615)) (node (lf 794719) (lf 1098992666072973360) (lf 794719) (lf 794719)) (lf 3506497) (lf 1135030259721961496)) (node (node (lf 9076653869361651925142) (lf 1044957723055947856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315742795) (lf 114356457701436) (lf 7315742795) (lf 7315742795)) (lf 3375481) (lf 9150404811357684154414))) (node (node (node (lf 1188959098322862084) (lf 1004393986301149204) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15638077639) (lf 828743699860488212) (lf 15638077639) (lf 15638077639)) (lf 16980598971) (lf 1008919579315667022)) (node (node (lf 10478164998020038606868) (lf 105015708942384) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16376365204) (lf 101160975794218) (lf 16376365204) (lf 16376365204)) (lf 17248821441) (lf 1135026961187029008)) (node (node (lf 128104447402121) (lf 1099000916973879352) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153045214564843680) (lf 936846584397135922) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260747) (lf 864793387331960860)) (node (node (lf 136902151184553) (lf 1044957723861254236) (lf 136902151184553) (lf 136902151184553)) (node (lf 7315726417) (lf 127550597431364) (lf 7315726417) (lf 7315726417)) (lf 3506559) (lf 9298167915131978907694))) (node (node (node (lf 13892968591) (lf 945837291984273428) (lf 13892968591) (lf 13892968591)) (node (lf 15772377291) (lf 936830093601931284) (lf 15772377291) (lf 15772377291)) (lf 114852675792889672121417788) (lf 117653515730960)) (node (node (lf 1564827) (lf 120952655151152) (lf 1564827) (lf 1564827)) (node (lf 66526426882073) (lf 101159096746032) (lf 66526426882073) (lf 66526426882073)) (lf 3375389) (lf 117659019165720)) (node (node (lf 4362477615) (lf 114355585286212) (lf 4362477615) (lf 4362477615)) (node (lf 1990851) (lf 936849882932019256) (lf 1990851) (lf 1990851)) (lf 3391835) (lf 1135043453861691420)) (node (node (lf 8389107771) (lf 666607515668217864) (lf 8389107771) (lf 8389107771)) (lf 16846315699) (lf 107214061027352) (lf 9298167925027583557696))) (node (node (node (lf 1946361877) (lf 1004403883113906214) (lf 1946361877) (lf 1946361877)) (node (lf 1712209) (lf 8560090982201348735014) (lf 1712209) (lf 1712209)) (lf 115457138689183988937637950) (lf 102265856147472)) (node (node (lf 4362346513) (lf 97862910771250) (lf 4362346513) (lf 4362346513)) (node (lf 9224371956382669815962) (lf 127550328635440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195179) (lf 1135009369000722456)) (node (node (lf 4094058517) (lf 1044957722384859206) (lf 4094058517) (lf 4094058517)) (node (lf 7449927719) (lf 1044936275599753272) (lf 7449927719) (lf 7449927719)) (lf 3309923) (lf 981897979739455566)) (node (node (lf 96718788228421268288241696) (lf 828737102790721544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712130803) (lf 123158389325852) (lf 9298276029010826690656)))) (node (node (node (node (lf 4630683653) (lf 936823495659749384) (lf 4630683653) (lf 4630683653)) (node (lf 12027736550504854511682) (lf 828743699055116308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1153058410315284712) (lf 1116999922186387510)) (node (node (lf 84628054252200188107210772) (lf 105015708942378) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16309182611) (lf 4563796010) (lf 16309182611) (lf 16309182611)) (lf 8658067521) (lf 963875879145439248)) (node (node (lf 127004935774343) (lf 1004417078461595704) (lf 127004935774343) (lf 127004935774343)) (node (lf 1843423) (lf 7248478256) (lf 1843423) (lf 1843423)) (lf 3195205) (lf 113260972589084)) (node (node (lf 4362543159) (lf 1004423677276291154) (lf 4362543159) (lf 4362543159)) (node (lf 137454927306954) (lf 127550328864828) (lf 137454927306954) (lf 137454927306954)) (lf 3539321) (lf 8264979110216524578862))) (node (node (node (lf 11342520455) (lf 801722103908155412) (lf 11342520455) (lf 11342520455)) (node (lf 15570960582) (lf 8117396136133673811988) (lf 15570960582) (lf 15570960582)) (lf 16846250171) (lf 1008923977362178134)) (node (node (lf 221207) (lf 12818350128) (lf 221207) (lf 221207)) (node (lf 48934106587159) (lf 7248314410) (lf 48934106587159) (lf 48934106587159)) (lf 3285391) (lf 11274518552)) (node (node (lf 1044936279962468488) (lf 12818513980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 876647) (lf 97862441009202) (lf 876647) (lf 876647)) (lf 3195219) (lf 1135009369000722460)) (node (node (lf 136351858475176) (lf 1099000919389798492) (lf 136351858475176) (lf 136351858475176)) (node (lf 13577380159482921549904) (lf 9003056057440805912656) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 13087604752) (lf 8265105215404137693238))) (node (node (node (lf 1204243) (lf 1044916484390510612) (lf 1204243) (lf 1204243)) (node (lf 1810635) (lf 9003001981259928535060) (lf 1810635) (lf 1810635)) (lf 1153060609606975708) (lf 11274518544)) (node (node (lf 1826967) (lf 7248273456) (lf 1826967) (lf 1826967)) (node (lf 1549304248486510616) (lf 936849882931986480) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3522845) (lf 138549740404760)) (node (node (lf 3959873587) (lf 122610311200836) (lf 3959873587) (lf 3959873587)) (node (lf 7852597349) (lf 1044936275599523896) (lf 7852597349) (lf 7852597349)) (lf 3244381) (lf 1008901985317683246)) (node (node (lf 68723839311901) (lf 747672308961034248) (lf 68723839311901) (lf 68723839311901)) (lf 8389599349) (lf 113262784528408) (lf 9298122896727891165262))) (node (node (node (lf 3691192343) (lf 1004411579695415334) (lf 3691192343) (lf 3691192343)) (node (lf 1712335) (lf 7674674288259443916838) (lf 1712335) (lf 1712335)) (lf 2105567) (lf 119858042454032)) (node (node (lf 15033958561) (lf 122607492595762) (lf 15033958561) (lf 15033958561)) (node (lf 68725718605853) (lf 114354578554928) (lf 68725718605853) (lf 68725718605853)) (lf 3522863) (lf 963883575726948376)) (node (node (lf 7852236857) (lf 1099000917913403462) (lf 7852236857) (lf 7852236857)) (node (lf 16040911047) (lf 1044936275868319800) (lf 16040911047) (lf 16040911047)) (lf 3309929) (lf 981902377785966678)) (node (node (lf 140750441922744) (lf 828737105475076104) (lf 140750441922744) (lf 140750441922744)) (lf 16577880279) (lf 107214867333178) (lf 747672311309844488))))) (node (node (node (node (node (lf 155653) (lf 122604673695752) (lf 155653) (lf 155653)) (node (lf 614467) (lf 1044909887320457224) (lf 614467) (lf 614467)) (lf 2039929) (lf 138551552704636)) (node (node (lf 12282159239) (lf 1004423674323501094) (lf 12282159239) (lf 12282159239)) (node (lf 63228026216531) (lf 990883183661121574) (lf 63228026216531) (lf 63228026216531)) (lf 2056383) (lf 837765192095219728)) (node (node (lf 1867944) (lf 105015306715186) (lf 1867944) (lf 1867944)) (node (lf 139103322218715) (lf 7248314416) (lf 139103322218715) (lf 139103322218715)) (lf 3359035) (lf 981902372551442456)) (node (node (lf 1499191) (lf 111057922941002) (lf 1499191) (lf 1499191)) (node (lf 1621361843598311524) (lf 127550328700988) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3441009) (lf 1117012565630582874))) (node (node (node (lf 9597689991) (lf 105012488142856) (lf 9597689991) (lf 9597689991)) (node (lf 14430101703) (lf 1044916484390125588) (lf 14430101703) (lf 14430101703)) (lf 2056315) (lf 1135014320964337722)) (node (node (lf 14698111123) (lf 127556167467050) (lf 14698111123) (lf 14698111123)) (node (lf 14832787605) (lf 127550328537130) (lf 14832787605) (lf 14832787605)) (lf 1056833) (lf 981897974504865808)) (node (node (lf 1035927981128999046) (lf 1044940129259290680) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 53332555800657) (lf 127550597431344) (lf 53332555800657) (lf 53332555800657)) (lf 3162439) (lf 837765192095219740)) (node (node (lf 4362543129) (lf 127556167467096) (lf 4362543129) (lf 4362543129)) (node (lf 7449731119) (lf 134148204101692) (lf 7449731119) (lf 7449731119)) (lf 3416479) (lf 9150449847353957941294))) (node (node (node (lf 3154255887) (lf 105013293056020) (lf 3154255887) (lf 3154255887)) (node (lf 50033081278475) (lf 1044916484390223892) (lf 50033081278475) (lf 50033081278475)) (lf 68727732019261) (lf 1879244816)) (node (node (lf 1319067) (lf 122609103093808) (lf 1319067) (lf 1319067)) (node (lf 1108007568553951430) (lf 97860561813552) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326217) (lf 119852807454744)) (node (node (lf 26941189349415) (lf 127558314950716) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990885) (lf 1044932977064869938) (lf 1990885) (lf 1990885)) (lf 3490135) (lf 1008919572671741980)) (node (node (lf 104466155454618) (lf 1099005860212703327) (lf 104466155454618) (lf 104466155454618)) (node (lf 7852679251) (lf 1099005860212736104) (lf 7852679251) (lf 7852679251)) (lf 113262784528400) (lf 7896134310629814681664))) (node (node (node (lf 10403094675) (lf 1098983322371915796) (lf 10403094675) (lf 10403094675)) (node (lf 100949364644900102929432590) (lf 828753594659766310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1056879) (lf 113254932381712)) (node (node (lf 2214830105) (lf 134148203995184) (lf 2214830105) (lf 2214830105)) (node (lf 104576584825608357357895706) (lf 1098979471933243440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490079) (lf 1008901980485435416)) (node (node (lf 133053390700723) (lf 7248535620) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443580645) (lf 7674755362948341383224) (lf 16443580645) (lf 16443580645)) (lf 3440993) (lf 927847087629516864)) (node (node (lf 516143) (lf 74770817613832) (lf 516143) (lf 516143)) (lf 16712114405) (lf 138546787147800) (lf 9298167932724164952142)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105012487749640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1728707) (lf 1044909887320686600) (lf 1728707) (lf 1728707)) (lf 66527500640313) (lf 1008913530592428078)) (node (node (lf 18143619751945) (lf 105014501408806) (lf 18143619751945) (lf 18143619751945)) (node (lf 12470512453668770955282) (lf 91266713419814) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1958111) (lf 1116988373152940048)) (node (node (lf 10847144907794593103878) (lf 122607895019576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980386013) (lf 114355115524144) (lf 16980386013) (lf 16980386013)) (lf 3408193) (lf 1117012562409111576)) (node (node (lf 101717107957927) (lf 990906273606893648) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904835899561) (lf 990902974870536252) (lf 136904835899561) (lf 136904835899561)) (lf 3539313) (lf 6863008546213539004462))) (node (node (node (lf 13355835527) (lf 1099000913752653832) (lf 13355835527) (lf 13355835527)) (node (lf 14430036103) (lf 7674647256766074994708) (lf 14430036103) (lf 14430036103)) (lf 16980599027) (lf 1008913531800387648)) (node (node (lf 10478164982626875818004) (lf 134155384815658) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14765670548) (lf 1098976173398310954) (lf 14765670548) (lf 14765670548)) (lf 17249050817) (lf 1008923970718318608)) (node (node (lf 15637749927) (lf 101162318291000) (lf 15637749927) (lf 15637749927)) (node (lf 1153045214564942032) (lf 7674674294856513683506) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162443) (lf 1135002771930857500)) (node (node (lf 106115288719529) (lf 7248535640) (lf 106115288719529) (lf 106115288719529)) (node (lf 16040911023) (lf 127550328864836) (lf 16040911023) (lf 16040911023)) (lf 3359103) (lf 8265123225404600696878))) (node (node (node (lf 5301985295) (lf 891794096455729172) (lf 5301985295) (lf 5301985295)) (node (lf 12175328519691862294538) (lf 1098959680724041748) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68726792364093) (lf 102258473893904)) (node (node (lf 1826977) (lf 12818513968) (lf 1826977) (lf 1826977)) (node (lf 9076798001593970114710) (lf 990889780730806320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408153) (lf 95668786282520)) (node (node (lf 130854635823270) (lf 134155384815676) (lf 130854635823270) (lf 130854635823270)) (node (lf 1892547) (lf 1098976173398786098) (lf 1892547) (lf 1892547)) (lf 3277145) (lf 1117012562409111580)) (node (node (lf 4362575931) (lf 134155384815724) (lf 4362575931) (lf 4362575931)) (lf 16443662547) (lf 136352529055760) (lf 9150548936441364922432))) (node (node (node (lf 14161436819) (lf 860285396503117862) (lf 14161436819) (lf 14161436819)) (node (lf 8781650092566125297806) (lf 990883183661023270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 974959) (lf 138546786828304)) (node (node (lf 2214797329) (lf 105015306321970) (lf 2214797329) (lf 2214797329)) (node (lf 8191345281055680184474) (lf 115454224334896) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227943) (lf 1116992771199516696)) (node (node (lf 4094107699) (lf 134155384815684) (lf 4094107699) (lf 4094107699)) (node (lf 7986815079) (lf 936849884811231288) (lf 7986815079) (lf 7986815079)) (lf 3539297) (lf 1116998271979421760)) (node (node (lf 1564847) (lf 74774038839304) (lf 1564847) (lf 1564847)) (lf 8121147479) (lf 107215269134364) (lf 9298167937122211463254)))) (node (node (node (node (lf 13020315782) (lf 891787499385962504) (lf 13020315782) (lf 13020315782)) (node (lf 1459221259480481796) (lf 828743699055067156) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 113643749955258445145505848) (lf 878307492667850806)) (node (node (lf 48930482233353) (lf 12818186282) (lf 48930482233353) (lf 48930482233353)) (node (lf 14430134419) (lf 97859890708522) (lf 14430134419) (lf 14430134419)) (lf 8658067577) (lf 1135007169977434128)) (node (node (lf 127005338443943) (lf 1004411580903374904) (lf 127005338443943) (lf 127005338443943)) (node (lf 778331) (lf 115455969345584) (lf 778331) (lf 778331)) (lf 3522881) (lf 1135043453861691416)) (node (node (lf 9076653869361651826838) (lf 114356457824336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315742763) (lf 1098992666072973372) (lf 7315742763) (lf 7315742763)) (lf 3424633) (lf 9297978763947629002798))) (node (node (node (lf 1188963496369373188) (lf 105013292957716) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 14027382921) (lf 7453313349478921994260) (lf 14027382921) (lf 14027382921)) (lf 16846315739) (lf 1117005970372755534)) (node (node (lf 10478164998020239958036) (lf 122607894986800) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1761367) (lf 4563894314) (lf 1761367) (lf 1761367)) (lf 3162371) (lf 1117015860944044048)) (node (node (lf 12416524425) (lf 12818350140) (lf 12416524425) (lf 12416524425)) (node (lf 843877) (lf 990889780730888242) (lf 843877) (lf 843877)) (lf 3293515) (lf 981886979388424220)) (node (node (lf 105565532897448) (lf 120953527591004) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315726385) (lf 134148204101700) (lf 7315726385) (lf 7315726385)) (lf 3539327) (lf 9298276001523035996206))) (node (node (node (lf 26939175854089) (lf 122605479329812) (lf 26939175854089) (lf 26939175854089)) (node (lf 129207314800843) (lf 9002947938064399990804) (lf 129207314800843) (lf 129207314800843)) (lf 114852675792886373586534460) (lf 123151744958480)) (node (node (lf 1826971) (lf 122610311200816) (lf 1826971) (lf 1826971)) (node (lf 66526963769369) (lf 101159633616944) (lf 66526963769369) (lf 66526963769369)) (lf 3391773) (lf 119858042454040)) (node (node (lf 3288719377) (lf 122609505796164) (lf 3288719377) (lf 3288719377)) (node (lf 1089999768121016514) (lf 945857082320977976) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3490139) (lf 819750800967778350)) (node (node (lf 68723570860061) (lf 7674512142180183867400) (lf 68723570860061) (lf 68723570860061)) (lf 16309182643) (lf 107214597963800) (lf 8043744299713359953998))) (node (node (node (lf 10182728842672787832836) (lf 105014501015590) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 6510223439) (lf 801732000385220646) (lf 6510223439) (lf 6510223439)) (lf 2105595) (lf 105564391079952)) (node (node (lf 6509830161) (lf 122607492431922) (lf 6509830161) (lf 6509830161)) (node (lf 1810525) (lf 7248248880) (lf 1810525) (lf 1810525)) (lf 3244331) (lf 963875879145439256)) (node (node (lf 7852236851) (lf 108858899685446) (lf 7852236851) (lf 7852236851)) (node (lf 6912794663) (lf 101162318233656) (lf 6912794663) (lf 6912794663)) (lf 3342691) (lf 1008919577503727694)) (node (node (lf 96718788228421268288176160) (lf 7453313342881852227592) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16712130791) (lf 136352529055772) (lf 127558314950719)))) (node (node (node (node (lf 1105927) (lf 105012487979016) (lf 1105927) (lf 1105927)) (node (lf 12027664488512300269574) (lf 81367887380500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1153058410315284664) (lf 1135014320695902262)) (node (node (lf 84628054252200188107210760) (lf 12818284586) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 120410953375891) (lf 111055640854570) (lf 120410953375891) (lf 120410953375891)) (lf 1056889) (lf 1008911876090232848)) (node (node (lf 100617059360903) (lf 1004418177973239864) (lf 100617059360903) (lf 100617059360903)) (node (lf 1827035) (lf 134148203937840) (lf 1827035) (lf 1827035)) (lf 3227973) (lf 117659019165724)) (node (node (lf 3825655833) (lf 1044950569250971730) (lf 3825655833) (lf 3825655833)) (node (lf 1639378441399517284) (lf 7248478268) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3187075) (lf 9150422825756193669166))) (node (node (node (lf 11275411590) (lf 1004400583371014164) (lf 11275411590) (lf 11275411590)) (node (lf 13960265864) (lf 828743702544842772) (lf 13960265864) (lf 13960265864)) (lf 16846119099) (lf 1135024766928781398)) (node (node (lf 221199) (lf 6375899184) (lf 221199) (lf 221199)) (node (lf 65426915254295) (lf 1044950569250865194) (lf 65426915254295) (lf 65426915254295)) (lf 3318163) (lf 95660598853656)) (node (node (lf 10994736881380318601250) (lf 14965997628) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 942187) (lf 1044932977064706098) (lf 942187) (lf 942187)) (lf 3277139) (lf 1008911876090232860)) (node (node (lf 136352328261800) (lf 127556167499880) (lf 136352328261800) (lf 136352328261800)) (node (lf 13577380159482921549872) (lf 1098992666073202768) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 107214061027344) (lf 9298023806540972556346))) (node (node (node (lf 3422724115) (lf 1044957719029415956) (lf 3422724115) (lf 3422724115)) (node (lf 1810641) (lf 1044916484659019796) (lf 1810641) (lf 1810641)) (lf 140754468946140) (lf 95660598853648)) (node (node (lf 1564815) (lf 12818677808) (lf 1564815) (lf 1564815)) (node (lf 1549304248956297240) (lf 101160975794224) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3359007) (lf 819750793317302296)) (node (node (lf 102816619585683) (lf 127556167467076) (lf 102816619585683) (lf 102816619585683)) (node (lf 7047258181) (lf 101162318004280) (lf 7047258181) (lf 7047258181)) (lf 3277149) (lf 1116988376374771758)) (node (node (lf 8389107741) (lf 74770012258312) (lf 8389107741) (lf 8389107741)) (lf 13724936103172250681444) (lf 117660831105048) (lf 8265123242996786741326))) (node (node (node (lf 5838675991) (lf 1004413778718703654) (lf 5838675991) (lf 5838675991)) (node (lf 15101206735) (lf 828753596807315494) (lf 15101206735) (lf 15101206735)) (lf 2105535) (lf 123156577386512)) (node (node (lf 319523) (lf 990896933328093234) (lf 319523) (lf 319523)) (node (lf 68725987057693) (lf 115454224400432) (lf 68725987057693) (lf 68725987057693)) (lf 3375413) (lf 981897974504865816)) (node (node (lf 7852204053) (lf 936859779543466058) (lf 7852204053) (lf 7852204053)) (node (lf 16577781959) (lf 1098979471933669432) (lf 16577781959) (lf 16577781959)) (lf 3178861) (lf 1008923975550238806)) (node (node (lf 140750441922720) (lf 74771354583048) (lf 140750441922720) (lf 140750441922720)) (lf 16577880247) (lf 113262785265742) (lf 1004393985495842824))))) (node (node (node (node (node (lf 286725) (lf 1004400582565707784) (lf 286725) (lf 286725)) (node (lf 680003) (lf 74774038937608) (lf 680003) (lf 680003)) (lf 66528306077785) (lf 878307492130979886)) (node (node (lf 14429642887) (lf 1044940128051331110) (lf 14429642887) (lf 14429642887)) (node (lf 12470512453668972421186) (lf 1044926379994873894) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2023663) (lf 864786790262095888)) (node (node (lf 1368103) (lf 122607492759602) (lf 1368103) (lf 1368103)) (node (lf 1810651) (lf 108857557303344) (lf 1810651) (lf 1810651)) (lf 3506491) (lf 1008923970718318616)) (node (node (lf 31339772796967) (lf 122609103372362) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904835915945) (lf 7248314428) (lf 136904835915945) (lf 136904835915945)) (lf 3457393) (lf 1117015864165466208))) (node (node (node (lf 10134560903) (lf 74774039224328) (lf 10134560903) (lf 10134560903)) (node (lf 15503843527) (lf 81371108605972) (lf 15503843527) (lf 15503843527)) (lf 8389615707) (lf 927848738507571264)) (node (node (lf 14698373275) (lf 12818677802) (lf 14698373275) (lf 14698373275)) (node (lf 16443400341) (lf 7248150570) (lf 16443400341) (lf 16443400341)) (lf 8657838145) (lf 1117005965339246608)) (node (node (lf 1035927981531652230) (lf 1044936275599810616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106390194929471084095537184) (lf 1099005860212703280) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3211591) (lf 864786790262095900)) (node (node (lf 8120705081) (lf 127550328922200) (lf 8120705081) (lf 8120705081)) (node (lf 16040943823) (lf 111057922768964) (lf 16040943823) (lf 16040943823)) (lf 3441021) (lf 9298023799943902789678))) (node (node (node (lf 5301739535) (lf 122605479100436) (lf 5301739535) (lf 5301739535)) (node (lf 12175328519692063694914) (lf 81371108704276) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 68727329366109) (lf 11274485776)) (node (node (lf 1319063) (lf 122609505796144) (lf 1319063) (lf 1319063)) (node (lf 999917328870719638) (lf 97861098684464) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457297) (lf 123151744991256)) (node (node (lf 25841409253391) (lf 12818677820) (lf 25841409253391) (lf 25841409253391)) (node (lf 1876163) (lf 8560280139982768406578) (lf 1876163) (lf 1876163)) (lf 3539287) (lf 981902372551442460)) (node (node (lf 137451705688242) (lf 1099005867393450088) (lf 137451705688242) (lf 137451705688242)) (lf 7852679219) (lf 117660831105040) (lf 8043708263219759530048))) (node (node (node (lf 12013707411) (lf 1099000914557960212) (lf 12013707411) (lf 12013707411)) (node (lf 113813078204559) (lf 91263492030502) (lf 113813078204559) (lf 113813078204559)) (lf 1056863) (lf 119852807454736)) (node (node (lf 2214830097) (lf 134155384815664) (lf 2214830097) (lf 2214830097)) (node (lf 104576584825607806998102042) (lf 4563894320) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522847) (lf 1116988373152940056)) (node (node (lf 133053122240658) (lf 14966161476) (lf 133053122240658) (lf 133053122240658)) (node (lf 1908965) (lf 936849883469054008) (lf 1908965) (lf 1908965)) (lf 3473761) (lf 963875884648546368)) (node (node (lf 1581247) (lf 936823494652854280) (lf 1581247) (lf 1581247)) (lf 16980549861) (lf 138551552344088) (lf 8265123247394833252438)))) (node (node (node (node (lf 1204359) (lf 74773166522376) (lf 1204359) (lf 1204359)) (node (lf 178127595151426) (lf 74774039166984) (lf 178127595151426) (lf 178127595151426)) (lf 113643749955258445950943320) (lf 1116999921649516590)) (node (node (lf 31337759285257) (lf 122606687453222) (lf 31337759285257) (lf 31337759285257)) (node (lf 102158438020456222074355730) (lf 91266713583654) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1958079) (lf 1135002771930857488)) (node (node (lf 10847144912192639614982) (lf 105015709040696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 2072797) (lf 1044949469739221040) (lf 2072797) (lf 2072797)) (lf 3440961) (lf 1135026961187029016)) (node (node (lf 7010591510958326464662) (lf 1004423677142073424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16712016041) (lf 1044946171204288572) (lf 16712016041) (lf 16712016041)) (lf 3277173) (lf 7084369475098456277038))) (node (node (node (lf 13356032135) (lf 860278798225293332) (lf 13356032135) (lf 13356032135)) (node (lf 15503777927) (lf 9002812830075578630164) (lf 15503777927) (lf 15503777927)) (lf 16980599019) (lf 1116999922857476160)) (node (node (lf 85837127663781805736280084) (lf 105015306240048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16376283284) (lf 101159096746026) (lf 16376283284) (lf 16376283284)) (lf 17249018081) (lf 1117010363385823248)) (node (node (lf 101716168335497) (lf 122607895412792) (lf 101716168335497) (lf 101716168335497)) (node (lf 1013431976714698912) (lf 828760193877082162) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195211) (lf 837769590141796380)) (node (node (lf 136902151184567) (lf 14966161496) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040714415) (lf 7248478276) (lf 16040714415) (lf 16040714415)) (lf 3383707) (lf 9298140893534214635566))) (node (node (node (lf 11745222791) (lf 936830092729516052) (lf 11745222791) (lf 11745222791)) (node (lf 14698537163) (lf 936830092259754004) (lf 14698537163) (lf 14698537163)) (lf 114852675792889672658419772) (lf 105557411430416)) (node (node (lf 1269911) (lf 6376063024) (lf 1269911) (lf 1269911)) (node (lf 66526963769431) (lf 97863783039024) (lf 66526963769431) (lf 66526963769431)) (lf 3424537) (lf 105564391079960)) (node (node (lf 130854635823246) (lf 108858027065412) (lf 130854635823246) (lf 130854635823246)) (node (lf 1990891) (lf 891813885987225656) (lf 1990891) (lf 1990891)) (lf 3342681) (lf 1117015860944044060)) (node (node (lf 35738222026781) (lf 666607514862911496) (lf 35738222026781) (lf 35738222026781)) (lf 16443662515) (lf 138551552344080) (lf 9298140903429819285568))) (node (node (node (lf 7748434236364146507923) (lf 1004400584578973734) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781650092566125265038) (lf 91266713255974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 974943) (lf 95668786282512)) (node (node (lf 4362346521) (lf 122607492366386) (lf 4362346521) (lf 4362346521)) (node (lf 9224371956933029675162) (lf 5906071600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309863) (lf 963872580610506776)) (node (node (lf 3825623061) (lf 108858027212870) (lf 3825623061) (lf 3825623061)) (node (lf 7047274567) (lf 9002947957855609290808) (lf 7047274567) (lf 7047274567)) (lf 3162467) (lf 1135012670488936512)) (node (node (lf 1581121) (lf 801715507710803976) (lf 1581121) (lf 1581121)) (lf 8121147447) (lf 113262784528412) (lf 9150593986731289870426)))) (node (node (node (node (lf 1409359877) (lf 1004411577682149384) (lf 1409359877) (lf 1409359877)) (node (lf 1459221259480481796) (lf 1098959680723828756) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 113643749955257345633878072) (lf 927848737836482614)) (node (node (lf 48932092846089) (lf 14965669930) (lf 48932092846089) (lf 48932092846089)) (node (lf 16309248211) (lf 101158828245034) (lf 16309248211) (lf 16309248211)) (lf 1056893) (lf 864793387331960848)) (node (node (lf 100616656707719) (lf 1004413779926663224) (lf 100616656707719) (lf 100616656707719)) (node (lf 778327) (lf 120952453791792) (lf 778327) (lf 778327)) (lf 3547567) (lf 95668786282524)) (node (node (lf 9076653868811560468630) (lf 122609506025552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181262891) (lf 990907372917112892) (lf 7181262891) (lf 7181262891)) (lf 3449251) (lf 7084387489496965791790))) (node (node (node (lf 1188963496839159814) (lf 122605479002132) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637995657) (lf 7674674278363839266836) (lf 15637995657) (lf 15637995657)) (lf 16846315707) (lf 1135020368882270286)) (node (node (lf 270363) (lf 12818284592) (lf 270363) (lf 270363)) (node (lf 48934106587207) (lf 127550328635434) (lf 48934106587207) (lf 48934106587207)) (lf 3187075) (lf 1135030259721961488)) (node (node (lf 15637881001) (lf 14965833788) (lf 15637881001) (lf 15637881001)) (node (lf 876645) (lf 1044932977064640562) (lf 876645) (lf 876645)) (lf 3457359) (lf 1008908577555300380)) (node (node (lf 1116998273120780456) (lf 122610311331932) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7315529777) (lf 1044949469739286608) (lf 7315529777) (lf 7315529777)) (lf 13086425104) (lf 9150449851752004452406))) (node (node (node (lf 44533509398537) (lf 990873288258060308) (lf 44533509398537) (lf 44533509398537)) (node (lf 1053962173398212802) (lf 1044916484390453268) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1153060609606975708) (lf 136347495104528)) (node (node (lf 1237135) (lf 127556167467056) (lf 1237135) (lf 1237135)) (node (lf 1549304248956297302) (lf 891813885987192880) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3440925) (lf 123156577386520)) (node (node (lf 4362477585) (lf 115455096930372) (lf 4362477585) (lf 4362477585)) (node (lf 1876069) (lf 101160975827000) (lf 1876069) (lf 1876069)) (lf 3539291) (lf 837765199477293102)) (node (node (lf 4362575901) (lf 9002677715489687502856) (lf 4362575901) (lf 4362575901)) (lf 9224480056519836713138) (lf 107214866432024) (lf 8265105228598277226574))) (node (node (node (lf 1220754) (lf 122606687060006) (lf 1220754) (lf 1220754)) (node (lf 5436465169) (lf 9002812839971183280166) (lf 5436465169) (lf 5436465169)) (lf 2105591) (lf 113260972589072)) (node (node (lf 6510092321) (lf 1004411580500721714) (lf 6510092321) (lf 6510092321)) (node (lf 68725987057755) (lf 134148203708464) (lf 68725987057755) (lf 68725987057755)) (lf 3309867) (lf 1008911876090232856)) (node (node (lf 7852154901) (lf 122608834936902) (lf 7852154901) (lf 7852154901)) (node (lf 15638257863) (lf 990893080339775544) (lf 15638257863) (lf 15638257863)) (lf 3178857) (lf 1117005968560816206)) (node (node (lf 96718788228421268019740704) (lf 7674674271766769500168) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16712130775) (lf 138551552344092) (lf 666607518017028104)))) (node (node (node (node (lf 2617319431) (lf 1004423672310235144) (lf 2617319431) (lf 2617319431)) (node (lf 12027736546106338197510) (lf 81368424251412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1121531563521933496) (lf 878307492936286266)) (node (node (lf 3959660571) (lf 12818350122) (lf 3959660571) (lf 3959660571)) (node (lf 133605092909203) (lf 115454224236586) (lf 133605092909203) (lf 133605092909203)) (lf 8658034785) (lf 1116998268757737488)) (node (node (lf 819750800968704134) (lf 105015709204536) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1827031) (lf 1044956066809086000) (lf 1827031) (lf 1827031)) (lf 3260741) (lf 123156577386524)) (node (node (lf 8120639543) (lf 1044957723190165586) (lf 8120639543) (lf 8120639543)) (node (lf 1957999) (lf 1044956066809086012) (lf 1957999) (lf 1957999)) (lf 3219847) (lf 9297996778346138517550))) (node (node (node (lf 2885902347) (lf 860288693830090772) (lf 2885902347) (lf 2885902347)) (node (lf 15570878600) (lf 81368424349716) (lf 15570878600) (lf 15570878600)) (lf 2072701) (lf 1008926176385433690)) (node (node (lf 778267) (lf 14965833776) (lf 778267) (lf 778267)) (node (lf 65426781003847) (lf 127550328864810) (lf 65426781003847) (lf 65426781003847)) (lf 3178761) (lf 102258473926680)) (node (node (lf 10994736874783047434250) (lf 120959097602108) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 106994141370981130044981282) (lf 97863783186482) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063) (lf 1135012667535654940)) (node (node (lf 1531963) (lf 127550597431391) (lf 1531963) (lf 1531963)) (node (lf 13577380159482921353264) (lf 127550597431384) (lf 13577380159482921353264) (lf 13577380159482921353264)) (lf 107214597963792) (lf 9298140900131284402234))) (node (node (node (lf 5570207763) (lf 105013293449236) (lf 5570207763) (lf 5570207763)) (node (lf 14765654218) (lf 9003056024455457079316) (lf 14765654218) (lf 14765654218)) (lf 139105000128732) (lf 100059182235664)) (node (node (lf 1826959) (lf 7248535600) (lf 1826959) (lf 1826959)) (node (lf 1794139) (lf 990893079265738800) (lf 1794139) (lf 1794139)) (lf 3408159) (lf 837765192095219736)) (node (node (lf 133602945163411) (lf 127550328922180) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852630117) (lf 1098979471933276216) (lf 7852630117) (lf 7852630117)) (lf 3318163) (lf 1135002774884286510)) (node (node (lf 532543) (lf 74774038790152) (lf 532543) (lf 532543)) (lf 16712114419) (lf 123158389325848) (lf 9150566958536455831630))) (node (node (node (lf 5838921751) (lf 936839988334166054) (lf 5838921751) (lf 5838921751)) (node (lf 15101206735) (lf 91264028999718) (lf 15101206735) (lf 15101206735)) (lf 2056439) (lf 136350717116432)) (node (node (lf 352291) (lf 1004423675128807474) (lf 352291) (lf 352291)) (node (lf 1567320846489067610) (lf 5906137136) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3391797) (lf 1008919572671741976)) (node (node (lf 7852236821) (lf 990902975072010314) (lf 7852236821) (lf 7852236821)) (node (lf 15503777959) (lf 108856349327420) (lf 15503777959) (lf 15503777959)) (lf 3244397) (lf 1117010366607327318)) (node (node (lf 1153027620231119008) (lf 891787497708158984) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577781975) (lf 117660831776854) (lf 74773166374920))))))
set_option maxRecDepth 524288 in
private def p16904 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc411f4c4d81420bec21382e4987b093c613c0a7087a0bc2608c4a503e9303660380b09817129c0fa8bfb043530265fc83c097ff161c1e0458d8a2a16325fccbe106552fb6268851297c315a42c54bdd875e053a27cc58f0ac503e60f380f889cb148427244e789f2139a5ecc36702090096012802701c12f4e06185748b6b089416545b389320bf419345b180da0f540b445af83d6302a2d6c31317c116961008bec8b4707b4613459f81d630222cec2d317b9085600c82148b2f08046064591872e30422c4c31517fd15ae0658bd8865312a45fc41f783be07da09ec0ff0279050607f8140827f03fc09f421b86260ca2101c2030435088610182208317078c0c5410f81fa043a085c0fd0215043607e810c829307940a4424b840a092a0f9c1df03e515561048bd28a2f006c108428b840e0a2a10ec2030439087e101821e8447080c1114287840e0a1a147c207051d0a26103828885cb0c5417244e18a2e138228ac5170a2913ee28b84fa818715ac06144d98ad61362284c56b0aa913462b584d0898b142426245878b12161a29bc5890a6d150e2cb85428b1f16942d145538b4a154a27fc5a509fd15c62d78570896b16bc25a45518b5e154229fc5af0a7d14162d785048a0316bc28045838b06163a2aec5830ab915362c1854c8ab716442ad45318b2214c22a5c59f0a9515be2ce856e801b167400645398b3a14e2239c5b508e515d62d984728ae716c423945718b5a11ca19fc571067d15be2b7833e89cf15d419f44e58ae60cfa061c4e50185138e27180c289c3139c06144dd89c2030a25ac4dd0185003625a800c89ab03ac18983290ac6169426a809f015e168c21484510ac216bc2828177038707840e142e7862a0b9a171c31505c50b0618b82c085870c5c161426586320992124c20504910936102824c848f0814123428d840e0a32193c313064d30ce0f48c3c83ff04ac61940f981f207fa2afc1e90abd305607a8c14983f0e5c60f4c0f87aa303a5f2c20117c92f9e1018be697fb0c745fe414d83da0532138c32104e10bae18e82ea84af082c12b426b864209aa134c32104d109be190826e832307ac0c8419583d606520cbc1eb032d071e0f481c6838b07a40e242a1841a0a82166c31f05990b2e18f82ca85930c7c164418f83d6063a0c9c1eb032508c61048230858b0c7c16242c7863e0b1a0fdc1e703f507e60f381f886630c6c19842f3863a0bca177c31d05dd0bb618e82ec85e30c74178432f86360cba196c31b0659310e1048c4298970da40824be3863e2f8a5f4c1eb17d1312604d8565099f165c26744df89be030a623c01b042d31161a583e88a8b15ac2a245038b2e140a5fac02917e9310e017837f0461013e0278014988303a40e7809f015d30fe075856d015e136e28b84da987b10cc0e3432b86260caa61dc5650b2b165c2ca4c3986f20e4261bc47708fe115a61ac31f07fe08ac16541c983d20722619c029007913e628484f88023004401e4c31801e00f2617c02902491e960aa87a48abf10cc0e444c386de00841c280350af6157c261412186f204820e5c1e9039530b60f48433039530ae24a83db08a105460f6815098530d741c24c27829a0eb41d48354984b09045e9823e83ff12cc0ff421586ba0852611ca1b13c6024456e4c2183d20f2c1e781c6983f03fc02081408a43157c2904c1d86d20fa260dc5230997142426546eb86fe1baa60cc4ad08b9131e13c80f5008a01662b38589098e016260bc4b301f207f260ac313094609e4194421384020d84109453d86be14f2609c20906420c7c118433389660cca608c041027d0cce18d80f90665303e03682a08313078c0c444c18982146a606c019042500b6104802d00a608c2605c0150dda057c0c94c0986260ca40568c078ac630162d284d4885f10bc21683549807079c25881af03fd30060f381fe97ff0284172426d8642014c1364bfd886a0a5c1774bfb8a2615a62b5856897f30f8c22d4bf787aa01b40b34bef867e2fbc1ce4be786ea008c11044c18b3e13025b9cbe706ce2dca5fac02f047d108e12e8240883f108c23b841e97e709641204bf1896e1462107c201041d2fbe2be859d0add085e100821697cf2f9c5ba4bed84260e745f5c51d0aff16442bf4be9880602240c9452d8a5a167428c4be7876a2b725f2c3630036085a5f1c40301120b225f0c0eb01860c9c26e85af0ac113262c184c897bf030c2a985a509bd2f7603e83ed013a10545edc4d10ad616625ecc0c9018e0544243819497af0c6c199446187260e72136c3af04d9053e0f6814e88bf117c23a84608a6b0c8413644f18a6a13c2292c59d0a5912de25b85248af3167427844f7872a13da003c00700060e5409f453d88920e7225dc4bb0a7912e625c85788a4f12e429344f78afa0e7225ec4bd09ed14d62ce857c89d7167c275414b83da052a25ec4bd0a692f56275859f09e513a62ce84e889eb164427a47b786e20e12043c083010e0052376c085010200520fec1e703f91bae017812483eb077c0fa419b83361bb40d4819f0dd51bb60cd87b7033a1be20cdc1a7033606943764bd384f608c25e8c3b9076e2dea5e7c067179b0f3c0b34bc7978e170c0aa86069797054c342c1570d092f265e483b707662bca5e4caf507722e825e3c15302ae16f2346c15302ae1a32108c2010421) (ReplayFast.packedGroup 6 0x147c28b404b86360c84380404997f221744e08d0305ea1c1c3fa831b06220c74190830f0e1e178c2f287030e261b2c05080eb0e2a0a8c4b0899f1352006c109805f056e0aec28c8049096a138c2b0853700960994232821a80970c6c389832104ea1c0a024c0490096003238acd03061e11ec244841b06361c4c18f8715135134262ca841497f3340c23d831b063e122418782a90e2626a420d87148e031bfc16787008e1b0c6c18e870b0e0e11ec24489a908361c32288c1570a21113e5fc844e9a0f111c4e04d039366340c18d831d0d89341618f831d10bd0a3600780671826240c1a4828d04ae0b844c1470d859e1c32681c48308f61172388c71307b61c42362c6c51a061c2c17e870e9a070be417d87129a0330040cd4cff8326066a67eccb7120533ee15b897299f306540b24cf7863e0c7417b82fd0e8d306e60d807497ff0b642a5c54b0a35144625283a101e609dc28881f697c32f841e0451197fe1442383c321063e1bec18d870704ea264c18e870504ba26cc17c86c299eb0dc400f8145021933ce03482a0996f019c03b485f841a303a019c85f006510f621e80a703951b163628cb70d8d33c61ae8384911b22343574cef85a60a2a676c023021933ae145800b0441332621882ea99730dc400f810c9393063409249c3886611624dec371195525a62018cb8926308c4015824091570514466489d904a104a285cc65096a142a0fac0e903e90a3603083c905192196048803490bf05540864829872a0e72412c5150b351efe3df87c105f21cea370c6e11851203619c821686bf0d8400d85a4842b085c260803482b30d7c08f80fd03d207ac4178969104a059466483c3101a056443288ab04020e544a58179126204d409b8829042a270a406c82f101a05f40bd8844901b3324412882f101a20fc09b8835076a2162406c1e903d605941e18cc9104a0d7c406817f12692036100811f01fa05fc485889d026a04dc1ca880d1286085610a84e586e21392412c969139220bc4b1885f104a05f449548258402047c6648135026e20944de88dd114e007c10a8371028a1464274810c86bf33ac1b1835f12c533ae0f481eb02b20d8466a89c899d3007c670496983d207ac66a415982b225a2417c1e903d6328a1c2c40d07091b862bd8521041d04860aa81570dc1047e417811f105e07ac0f6812d0241339e223846099cb0e4c671c361089a1692670c019042e130401944e7872e139c60f4887898a00d208fc11f110e08fa08fc12b023d137628184dc99bf01f465a8cdd97b6026a66dc021006906de0f581e7036d3366010808f0069335e0b281630696003c093496983d207ac4b48cd511e10cfe19f838499970e542b7424b872e092a448c129020914ae25d852a911b0b4c16a86ac8d5f1abc32b82d10d69221e0f581ed06fe00bc0934875812e00d2438c36f040521b60208397049921a603683d502d513ee27d8472905f21a466581e903d6223443a8891105e328c436816d10e204dc1da8886912307a40f5817f02e622444368cd5879e0592669c405037133460108220999f0f24030828a836f33340db41b583d6079c0da4ccd88fa122c20d4ccb999221b423e81eb0916079c625889102e221c408281b70716106a664c1e903d605941a28104823f07ac0f68029023d0b0616982c087a70784214857087a30f4c1e84cc7819214d220bc3271876105a3dec1dd0f79331600f8019006a13041084cc3814e10f41774cc189520f8c20e4cbf813e10a40e14cbd836632f227cc2fd01610b0603e83ed0581115627c8454997b12c46004cbb87de068c2084c0d81d6028417c8c0d064d2dee65d8b7b08162f1265dc407081a2df265cc089059932de17b86ca996b0fb420947158e2a0b3c3844cb385220b12658c0ef03b2126c0d281f284a7094c17846a78d4e09e413b87e28d4f1ad413a86a6995f0ebc029826e9903320410b4cad85220b2202ac09f03c2039c02a80aa89af133c04c405589ae134c26784b500aa0262655c01f021d32a614c82ac993f0ebc64f4ca780e603940574c93992602ba040c081031d329629b85669947019c0b14ca181120b2a176c20d04160bb264fc05302a1326e1408c9a993b003c03b4c9b86160cba64bc24f192d326626c80ae992f11d423c82f101a214d2642c1ad180211dc23c8c84992b16ac0584c9389b2141a648c307191f093c12f4c8d899e1372645c35d042d322618382f089ab0bf426a4c8781a20bc219fc4b9067d320e088814d0296121c6414c8582220544641c0d703292f760298bdc99030e1463fc4b90a350096012801498fb093c197832d018a11d41784c7b8a12028421380c305760b8a63cc22904d5302e07b8c0a98ef154c2b141f583ea31d60588c7389b2144a638c36718c304dc0824c5d98c207f406280c918b9057606481fc823b04740ae801498df11dc23f845c98db04b46254c6b87f612421e8c3d1092131a623c8150887710ec0e54c67829e03446164c6583b6126c0fa4c5f8956317a631c2fd0932086a630c47508f2072c068814e98bf0c3422e44c782aa131a62ec14f0902072a5fcc58f0a190efe5fc83be98b712ac186832c98b31bb40ca4c5789560c34140832c98ab10f41794c538dda063a21bc27902ae302a0b0c437014605840e44c5186160cb226fcc0509bd16ae26d85aa989f)) (q (ReplayFast.packedGroup 6 0xd742cb474b86c6085a3a4c015045a0b2a38ac403194106261f7818884cb086c652826487330e6412b4713822e0652086c37102191c3e09c8bd88bbb17741aa452d859e14b2386c3a706a91c2e1818c7c80b30554022827900b230522c9c4a9083514fe05080eb016114b624f8cb489970adc667433b879a0a82192c3b5135d01d61928219070608fc2f18074849b32d429f859284430da4448407591060c7419d831f041a303c437832510f20d741c1870b042e14b4102817711260174172887d0546088444285230996093403a80a910ed09361ae82d31901088644282170a3a15fc28c8525096e0884004831b063e223c230839319ee093417d87488e17006c102433b90f20d7419282e511020adc19d853b0976149c28f82210e0f000410b433b91020c9410c838304760adc43c835d0a5a21f4172820f0a3212dc29282210676002412682e104ba2212296c383064a086412c823a86e7005c66c4325864a0ed41b94325863e0c841924373863e0c844608c4310d50dbe038820485cb0e0c1b5837106de14b43838373040a0dc41b7852d0e0e21ec2f182e502fe24e22f1c12b189514b61b783710a5a1c2c2f1870f02e621da2f1c38306420c7c6218c4e8a5b00c41b7837106d60c7c19083830a5a178c38682e5079e0f7406d848910f606546098711801e059a296cd050e1e01c4157837106d204142968129076a21aa387c38304091c2e18f83210e151c361c1817d04091c2e47b8c4310dd1c1e18f8321102e310c3fe45e3863e0c8448a8c4310e504be0978c2e8b0703fc0a2859089cf06340b2433d863a0c8412b42058092081419e886304ba0ecc428433d80920814273833d04ba160c15485e30e0e24bc4e684090dc1178e024820504ba178a383c31f06420dac364c9310475178e1da86c88b070974024896707662552273c3590b050cf6102833d04ba0c7c1908241126204d41a08104867b097411d426381fe0d646654205890611ec22e833d0092123424180df0636035418e82050bc6053c0e5826309ce0da402588910e0e26dc44788e1129222a4483814503821e6417b879a8e0f1c1c1da88d48e0f11342f2c3b51171178e23d80cd0bc60da460087070bca24bc491844d12191c1e23d84890841179606d848907d20f3c67f45e384c6139e4e689bb089a2532131c263088e112c4a44263936e11244a04205867a01242f28263040a0ed44db4263891a037c23d80cd063a07f40a782630f9d08162f2831f063a0ed41dc852d132e09644a488a9130e178c07f8205041a303c15d890712ce0f0c0e0835d09cd1c0e0d2870181362fb40f945e591c223541ac88b9112e179446282590d930ecc46345e5872a1184020857d0af2149460f824d03820b844588d051195178e4c382e11341169e04b8cc48b4b31fc614458386ba259a296c31f06420dc41b78324843f098410f433d90c601241da883686770cf419d8cea87bb310c11f4325911e310c4bb42e5863e0c844498c4312f50aee18f831d19e50a364428c4312e10a1618f83211886221411a801f103d042609a8104809326a41ee8049021226cc154885d12c20a3428c89c106c20a8c4cf820106360c7c18e832104b609744c1899307260b9416882b7057625cc1b58c43111603f42b7828500e61d2a172c31b07ba0aa442e8049063e0b9413a80730e910b9618f832100e61d02146c96107ba0aa428b885c82130f7418e832105ca146429c8109064a0a9c4cf82b712e60a3403b432585ea0c7c18e885d055a0834607890302e62512084c2e50a3214e4084807707ba0a9c4cf805b00ce14b2122c44d072a0d841ce4109863a0bd4156831f07ba0f34150800f009221740488823012624a425b8109007a08d4097897317ce222a084c31d05ea0ab418f885d041a303c481805d0202258400d8201091a037c06d831b09120c844c983250fae1f9c11d8c431262222c0cb83490f76095c4c18245001a04240a887a8843f008c1ba821e8a5b240c1e4828a87bb25841ee801b10ba271c23d84890836160c29689288b070064411847b019a04d429bc1fd0379115e61d841487bb0f7422b82830556271c1ed804906360c7c4d482d305aa0c3c3f643dd938e115c1e28363042e147c2c183dd138211244a2452d82e233f222bc9c706c6085c28f8583063e0c744cf820d181e240c1e3817710ba0a944d489b308ae341c1ee4457938e0124241847b06360c7c16982d507b6115c3f644e380fa03c4168849918920c9a264c52d04251196226839c86e700ac60942e59382258416ec361041d0aee18f8321135224c467d426382a61eba085c3610b49012e03383cf02d101264d48d0300920bd438387f508f60c44244810b138e1c3420d842700960b7424c82cf0d92178405080eb03ba0dcc4cf82af05760ae403880af09a6154425a857104c60b921b9c31f063a303c152890302ee217216ec10b138e122423d841b009210fc18d871082172584681804905ea1c1c3fa831b063e0c4418e832107b20aa4151885d133e017c15b82b912e6310c44584650a2e146428f84e90a9a077426486ff0e160b7421384951856169c2d085950ae210441d28373033e042a264cd030992096c4c144c986420c7c621888b01fa25841008d030e0e0c7412e8993126227041b58361072615bc14282750df9119600d80750992) (ReplayFast.packedGroup 6 0x15b6078849f090211e44d7856d0a2a1a24331869f9252167a335c199024203c416a866b02ae1a4624f872716f21e9a335c199024203c416a849f0e02054c3318b790d411926324868d0cd6120434d80f10d2119ae346859d090219ac34dc30f183119ae33580f10d7207745e489028d23055413c872b12061ed22cec1370b3a11e40fd459d8d1a1674341c1a90241115e24f83ed059e115a2cec1370d1a1a0c529838302421a2c16a859d0f42121c34f81570e4e05544c9878e8d07193c341468997da19760a9865c8d0f1e8c16983ed00fa1f2c344468394a61a2c090868d0d0604dc1c184870d221a6c34382d507da01f43e54691893a0e0c243869107da1a6e34d869f825a24e2348c0f105aa120423c8415113a166434785690d3d1a0e34681210d06294c3454683893a1a0c34889930cc51a0e07882d5090211e434183ef115222742b2868f0d3f24a4193464f949e1a7c0d4864e949f06940d386568ae328dc0b98b2c888315c4220840e8e4f0554393450d8a1a2f5a3d3c1550f4d088e011822294171a0c348487982aa1e3a435c1d903ae19b2431c30b04bd1e463c887288d07054c34147d181ca01cc43c47918f222f6c3d947cd82aa1ec2347c1530d1d1c06343865d094a01cc38080bb01551f2e0a9849d0cc62f5420a46898d0e197434484a519011abe44686af0d3a0b3c32947a58cba264c34147a38f421a6e34d86888d171e8c34547a182aa1e822cec49f01e216741f68057177210523d1c1570f451e860ab87a08d37054c34d468d8f961a343d2464b893e192c07a832b0aca165443581550db9192e24f86450c9603ac43146498dce055432b41218242193c0a986488f4705543d1469d8dca055432a468b8d16054c34e47cb8d1a1a7a3d6c48714ba1c323d5c7a90f620b443d547a985aa0b4c3d447099416293c5b346f9879a307237bc6b102aa1eb2377c15b16d51b0e09a812b03290276078809c894312840f944d5859e1c2437784d50d851bd637c87cb0dee0b3c37a81530dc51f2e16a82d30f951be63e886f905a21f321bdc37b04612e465c983b51721225e44b83b9076e2efa649c0f7191b03ac07886c0949f023c52746f98df2054c37346f78dee054c37245af810a16ba4e4ca5113911cee0e681d703b21cea642c6f701ca1cf2640c07d0e010f561e783d48f9b1eac0a987cc8f971f2c3d440b583ae2fb463980b498fb0d8467040ab81d2075c5f68c73015531d607481d718ea2fb2396c15303ae076439647d18fa2054c3d847cb82a61f2a632c3cf1839318e12e82b0989f0b3c3714c49855a0acc1e683e887ab0f541574bdb80e6039424a83db17b516ae21382fb014216aa2c7c3db093e163a61fc6610cbe10a41f78c3e8b5b0be405085ac987f22a42b948c5918a0b222a2c5450a2530ee1f6807d19ba10525eac0e517a9303e240847908b12fe618382ee915301ec1f788a897db03a40eb81f28b5702bc2d58c2a97b701ec1f789c0920f126403982fd120d255603e895497ab01cc66e489d835632c41ed889c80ab074402a4bb9987626ba5dbc0c503f92eae14182c093270b54078807b093a22e403983b91326026a1d8c08907612de60ee8b78920f039419385650ac6133c602890701352de617e83db0b1f163c19343b1986a0ec25b5c7ed03aa027c6494a5d844a271a386c3ab0e1929660d2870094af29641da8a568e0303bc3804a5388f225ea380c07303ae1c02149c2930591294610682090589283e1ef835487ab08341ea83548ad706b464281110ad528361c784208343068443549c9810e0b2a4e3c2930589163e2b285630b2a163c209846918551e563d987b511721e524e0ccdd082526ce0cc81ad08260fbc325490380e6240a4d7c2d5093e0caa2cfc07303520b5424f859f10f526a60448196920707744814455893e0f6c17e87af03ba11524d0cc3f0435267e07880ed0cf9265e168877e932713442cc886a930f0c0c1964983818a0bba4bdc28118a1167e05d859e92ef01ec0c4497387da0b0a4b3c4a30655258650683b5141d0ec638a822507612556646809a928b11342248b78928305144988bd50b21088e1ba8222813b0b5424f809d17b6104a49cc089032924c61ba8cec8a1b031c16540b78aa61432059c0b3016e02d2494c2f508b9241e05d80ae92070bf43d78c07016923de24c84d48d271a4c0d4819f0c951a4e349819d0cad19de33b88e184ea19f2465cbd116da0ed45b548c78b62065a462c2950029048e0178122917303c416a83ef00f6127c45c48c1860e0a4415548b986561594454c4cf0a0616540c4809b02ee104a447c3b51755222e447888a912f2edc1da8bb8911f0ee41db8a5c9117294c1da8a50910b0fbc03d8bd2910700a401381969103127c07882d5065521f602b8ce090f731241954879813602ec055486f86e2205a22bc4570655218e431832a90d70fbc20a48638aca0fbc684485d97e2165a428cc3b065520de1b888368e23063438889c8906f00643cc8033803e146429184e9098a00ca411c345068206344e4800f02d5205e1ae8c808ffb0b4c66f45af86a616ba27cc0eb09f113560e984d480b303d402c453f85f214fa3fac35d188d1c4e1b88cf088c30d84230443781ea10da042c0850e251fb60ea8cbe8f9f03a463247af81d6318a2c8c0ff0b211c2e13e870a8f33))) (q (q (ReplayFast.packedGroup 6 0xc5c18a87e704e6323a188c2e9062e0c4c18a83070fcd0ba618582e884ab0a8c12a42e984e60cb2162c315062e1f240d5870485331f044df40b5834a02d214bc1f7104a104212ac225058902fe10588bc804b09cc1fd8025130e02fc01283fb04e611dc1808cad018e0cba0f9c47908ee1cfa05fc02507f60c6418b80bf03e612bc38587d883e709cc012898707f502fe139802506660fec3fe87a108e20c6405f80b908ce0c5c12a87c50602316c3ed86fb0e8206ac0ed86a303e6055c28983bd09b2111c057807105650956012870b07f5009601287ad07f5009646083fb06ae0c44139820d04aa08f414c82970e1a09a413782e9019203740124255841a23041fd835704e6089c21a82970e1a0d5412a853501a23222052c0a50029231e3ba838f0fc5230618c8313062e1f5c46083fa8f5b0c1c155426781a2099c17943fb86320c5418b831304e60fec3d687e70fba1f34162c2c7058a035c243826e918b12bc4bd47ad87f60c2c15546ab98e607ca1fdc315062e09cc1fd87ad0d56316c3f546ab84e60fec1998317062a1eb43e487fd0f4211c405c874703b6231422383bd02ae1aaa462c3170f5a0c541fd827306661f2418586ab02ae234a3d6c27307f61eb41128319062a231462d87e0918b0c6413987a10ffa0fec3d68225062a1bf4352874306661f1c23880bf0172076c185897b095e0acc3ef80710356055c25083bd0a26111c64c47ad9936031c165847712f50eae18c8315062e031c0648c350faa089c1d5826e87f70c4c18a83190fba0c5c3f3820d06ae09cc3e687ad04de035c1fa85b5090e0fec13488bd84a20d5221cc0d7059909ae134826b0902321a053c0a718a910d621a843906a91ff61d987fc91530ed445e47fd8f420d6c4b287fd135921c618c831510e1227618c831706261f643eb8879895e0cb23e6c319062a0c5c18987e7044a1f722acc7bb0ab20bfa3e0c3b911bd0d5e1ab836712be0ecc4b243578f420d5c3e087fd0f9921c629484b70a62146412488518006085a3fec3170626101c107854b05ad1f361d989ac8f831f041b383b711b11f2e015823a8f830d9c4df42ff862a0c4c22382fe8f770c6418a8393048d1ed618c831710e11ece2a682d88f4f0c5418b805f0511156629285588f4b008410e47a191ca0edc4e54795895a07ea21bc2fd03b610da3c8c4a30435062e1f584870316041c0a84759998e0cba1fac3ff05950f461e8816481c3248448f80e087e70fd41f983548e7f08942da80d704dd1a660ab869888db01f416989728073128c01c432b893a09e401c85650ace16542c3840f08da0f0201cc0f504f20caa01bc039000200da396c72d02a7055c0a9866e8e5b1d640aa86748e5712bc1984729802a013c014815089f71db40ab867e86770acc19d82ac82930c640f283a509f60522391c30f08bd0226044871517c6048c463470197922baa2c9c3e30b2501d603a804881db005c10b40e581da0392149c3fb05251bde0d189768ddf0fec4e346e980321d2a369c4031271048e1bf81228d8f0c5463d46958d2a309235ecbeb041d1ae6204840b081a2c9a35ac7870efa0b4c36b40cf819e0bba2adc55b0a391abe03d807d0f751ab635686d9059e1b4a356c2d5132d1a7e07b8c0884970104125468f8d1e324c6424699894a07da204cadd1632102458e43bf89460efa2c6c09114610ef625283bd0b1a304234ac209047d1a46104823c8d1f324c344c0ef01d21b1a343c06907ad14b624f82cf10a214b20e1c66b0e5a07743934189831202ec0e1466b82ae1e9a32fc2cd0c5119660ee86a089af00c426b464b8046043a2d5c1a905aa241a1d8c3b1141516760e881d30e7d15ce0ee87c0816b01cc05a4455814231d21d3c3a70ae6120434d40e581de039433143a7874e15cc22a8c170d3911562b9859d14a603b41d38455090e192c0aa87a90c1a1ca43d9808700e6077465685ab0ded192e1d38455035211e40aa8791035a07ea2cec3a708aa294c2ce464981ca174e03986ee8b3b121c34e85cb0cd21adc24e80e500e607742d581a907b61ff437b86ad0522021c164457388f20e9c4bd868a88ab1a3422a8c170f99115660b86b4882f1a3c35043a788f20e9c0fd841704f20e9c20b8199035a16743248455059e121c0aa85d30cbe1b8a22ac64b01ea127c19585650b2a05541da86bd0dba11541f786e90ae6104a2cec649090209e40aa88b905aa03d424f83230e462de434d8794882f0e9c0cc86490646120424384170c8a167413a86510cb21abc11289c88cb303ac24f8b790d3619622cec3a70c92105c2db8323090e1674357865f9392021c11688c48b3b19140758199093e2de419586590aca16544d9857387b2303a20bc1ad03321e940f2859d01e20b5424f8481073e0ee413a8573181e30641ec82f5082d15ce07882d5093e0c4c33586650cbe19b41f788a9187e15942b98327084e0bd461e86668cd703c416a849f16f2264c34a459d81e20b540d68199093e120445c865f16f2167c34a856d85ea30621d3c64902420e9c0d480f105aa055c39386870d210e9e1d3812101e2192416a849f0b3a193c38081530cc62de43508bd10ad90e9e32481210cd60e9c0ab87270d0f09e4078848108f21a7a1d8c15710f10e9e324866b0332048416a81b90e0215b40a983b904ea1a1c34c83a70761) (ReplayFast.packedGroup 6 0x17b4280820b041a09741328cc90c55099625180f500a6189c1d08277008e0c64104820d01420be41e282650ac215a46378c670c3e07842158575096a0c4415f80790cbd140631685ed01ea014c3138277065f082c106863105fa1ebc2b18c05065e187c053862b03ba14fa1d7c28104bd014e1d7805289fb187c21380a70c55014e104820b00a609c2279c1af03f513c60d783f90326031c60144eb81d60be44d044dd8cfa05543ad446f83ba16aa235c6cd02aa191a22ac2f908a9102e2198c1887eb032423c814e878f191c0ab86ce8107020c1e343b987ea0ee444743f597520edc5d9437d84f223da115c46b046a08dc015846f02560fd4205889711960df40cd841f06d213740ce822b0761137611b846b046a232c205846f005604ac1fa889706fa066c20f8369045604821bec8cb04121b4c6298c5900ce0df444582310126327c09044d78106134614a83c6881708dc11a846b08de04ac20584b3896207ea205c8cb112e0ccc081879503f207ec06380c908ee11e40ca81510d2612cc0aa840b07d20a4c3d48c4f0d3912ce34981550dce11c60ce879288df00ac01e440b912e232c2068b7b08160edc5dd446b805604d401e446797922e42228c6ad0d69113e3ae81550cfd10e625689c2827f0d74107410d828a0e540868009027d0fee09a8c4a87eb00ac1048014851b0a34090434984620d2412b422b841205345ee814b07ca121c1bd822b009d0f961a785a2853f29f40a28ab284570824115808305920a7c1aa43cb8b622fa21e3c3f705910f1607582f904350ef60f183ef0ae90eae20189a8873b16943cc438586e20e121cbc09719b50e4600f887484d709ac621438d80f6137437b4357873a13c460f432f813e0754058431181d60be43c88c7705c5037634081570edd001e003818881a702a4065c73b0b3a1cca003c9ab03d207ac00389b10196335447c40cb800e26c408f80d901ba032c06988a1062213cc2758369127605b408280e1026e04d446689a519ea2072188c8a112760e5408f81c1115604f2003c8a106c2047c1978217119a051400385790afa0c42197c51d0afe0c461ca853d12750c160ad8b2a86070c7c63542e9813e075427c429d952e2b0c0e08ad283eb126c05082fb03e90a660aa83a3094600e413c8be0852f0e1c1c68354850b0d241a1839084d72f8c375425587f2064a0c4c11f03d207ac0f688bb113e06240ac88f104aa24d40e0878d0eae061c09b890e84ab22ec4b183b512b9062608f8145113d01064db8041076e2352020c98f12b609ac024835d040a006c10b851904b22604451804112b609ac102801b03120124172835d040203fc1cb800d0ade0a1412a89711376008c03a426b936e256c387881f06c2165c29184c50e1e207c00c826b06ce123406f80db08f603342448105025a04dc01a8151032a248c46a8c01051b06741d8426b863e0c8400f80210519062602f805d031109561e383c5031323fc682899a8303067c0ad842907b6062427e818083131404282818884a700e45fd86988183031c60040b987ca283a012c0c104a60c2c18c8255062a09cc06083330f8e00941ec846b0172119c19686fd0e8612bc25586a50fbe1f840ab81ab03b60a5c0fb425384e603041298347060a0a6406280c706060cb4174847704d60a743a443038606030214cc27305320302182c27301820a6413980c1018a0c4418b825506321d0414e802504a60d94139823b048200ac1a3801484a709cc060825506320c5c1298299018e0c1461a8740860b30d4135c27301820c141998255004a0f6423583190172119c18b87c50fb61bec0ed8301113a06ac1354297852e113a129c2730182009412983cb079a0c044c1832e84a709cc0608357041a0a64062843506aa0c04129430589560c14196435785320314188c30105d30bbc23a832c85330c0419740c1862e0c4c18c82550fae0c543ee80c1045a18cc052831706260c6412a87d7062a1f7414882990c660304115843517f1030612a8319062a0c4c3ee8273047608f401883170fae1c543dc8383004a0f6405c80c108ce1bfc174831107ee1f8c65d859909a202641488071060e0ab2188c31906260c5c3eb831519661f72174c1a3118d0b1625b820285330da40124267992a114212ac26704aa09cc1838c9684d70a5c22784a084cf095413982e904ce09ac25981f3058909ae1398255062a0c4c18b826a84cf095418a8317062609cc133826b83e61f9a133c2e9062e095418a826b09661f2414b802504ce0d9414c4267862e0c5431c825504ce11e41398c9b06160eac45e8758852f00941ec846f0172119c1d983b7052d0ba612a826b062a0c5c18987e7095e1fa2135c25504e607ca133c25505d212cc25584af04ce09ac18b83150fd21f243f5802507b211bc2338705058a0c441c184110b3614546584311862e0c543f580b9018209cc3a38cb1048201cc26b850e84d7095401283cd08f211dc139826a85d3099c01283cd04aa11e423b8315062e0c4c13987e704d708941354267804a0f3412a847908ea09cc127826904ce14d2135c43904dd09561358311004a09cc12a426b8622089418886ef05d20c44135831506260ef41ab863f04e61c3413780d704a20fd41aa43bd804a09cc1b2823a86af09cc12f426b862209cc127822504d50c4618882e90626)) (q (ReplayFast.packedGroup 6 0x71e0e280c50a7e071a104c2d50b1d077e1bc8133185d068600d81a083ab121c23c841a8343306c10b418184ee055c3b24039811e024c4f44011802200e205ac1df0142142a029c0190429011e0d580ef0d31004e078887a8023004c106832f00a6011c0c080110169060602980470616177c16986410023097400840b5859e0682029c20d0a0a0d4c0098347061e0fa403b82ae808f02d4029863b008e182c17a80590b8d014e05a8c1700a502d60c085f106a20d341a383530bba03bc17a849b0169068616885e0833b152c1084011841208f411d838f0021062e1fc841c83030c3c31e407989d201e201cc347007204120b4cbad076a2eba092cb9b076a2e7201cc0390272082411d8013041a097419740e3862e0c5414740af825a049204fc3610b2d01565f882168073082411f80af071e1a4414085a504f60e0c139803900aa038c02385bd0c12027c30640e3841202bc01c8b0713d2008457f823f071e1a4414085a504f60e0c139816901c617142e58c7d074203dc1df41698c6a19041d0869e81c708240578039160e27a40108aff0d2209ec140823f0706038c079801904a60cac0d583630429038e31985110356177a02ac209015e00e458389e900422bfc11f838f0d220a042d2827b070609cc1d183c10b0a1654071829900aa18cc3208053034e1442071c5cd19c2038c1b1840e80ab0e0c14c864106a604dc3ca8643183a0f6c58e4039841208fc1c786910502169413d838304e601545e380390b960554306403982d20a6401c860f0aca16540c083eb07da29443054181882a103c0cc879507b618420b4c3130b8a17342de83a103ca038c2d585650ac2159c2ca85870776105422081990f2a173a071c3eb07da29442e340558412083402381570b9a172c07b89670aca16540d085bf12d2171c02a85b6815f082411f83830d2209cc140827b0c0216ec2fe84a301ea259c14c83a10ace17e42c3804702ae0f02053c47f08ea107204fc03907422f8203fc2e110d901e61ba864a80ab06ac22b4053841601541d780530c62015429e862b008e181c2e1805905f217b202ac5c3008e181c17a805500b218b202ac053061a18c2029c5ed00a6039c2e1405380f2014c3178495030205a4023860703ca0f14057862d00fe11cc04f805480ff0c5418c862b0e16189a03cc07901c602bc64d862c80f30604106820b0c3e029c31580a100a618bc24a83c5008e181c0f28169062a11cc02ac05509c201e403f862880f301e416341818416083421484fc815f05a4029862f092a0f14023860703ca082c106831301d60bf405783270ac215a42ba83d309f905a602383a30c0d02be16a85d880a70154023860703ca0c443168313093203ac17e85050c52014c31580a1084e02bc363858b02d2189c1d2857505720af45ef82e282d3011c104820b04f608ec13485c307060e7c5e38279078102be2828629008e181c0f285ad00ff01f42ec4055808e181c02285c280a70c44316820904160834053830705d60bb424080d104e2189c30f81d505fa082410588f7171209845c6404784ca166c02380550bd2086c02985ef04ee01fc0d985f50ba2068c18585f280ff086c02985ef04ee0bd407c85f3182a159428180f90be601fc65e855f0be901fe07c85f30192174403d819d0346062c2fa84b1141901560238265068e17ac2b58104808f09942cd821b05ea014c104820d01ce0ba462e807f00aa06040b486170c260c6402381d300e6078404f8429015e134c26c84b50b5201e403e8c2b0c32186c1fb82cc82d30d4c009816901ce014c104820d12d215ac27886030bfa17ec2ff81a905a60c6402381e1013e01cc4aa41818c3a15ac302405580fe317410d805300260d4c0c2816b030218dc312831900a9060607382f50302188418c804703ba0c2405083070c450c2603d81e309be329a0c0c0e705ea174a03fc21b00a601fc02385da80ff086c03f85d50ad60d1c082407f80a6060462e807f013e175a0c0c3190bb501fe62e81e301ce179c2eb81d500fe030c283856e80ff0d4c1a38351069a0824106807900fe177416683f703021782179c48702990b1e104820d058d0ba6187859a8437086c18585ca843716e407580530b8a0bd41d084a304ea086c2b482e90b9a12c402985c5063208241068c5d0b820784179857507d613cc0fe85bf018e0fc416685c685e7082c1068425085210ac2e785c9095a2edc17942e9877a17040f084a305ea16e407580530b8a09d410d8563180a15a41d083190b7615ac2df82e907de173c2ba8309085617221dec4a305ea16e407580530b8a09d410d856907420c642fb85bb0ad60ef42df45f7841a082c05385c9084e0c3c2e745ab910216da2d2c49d094619022cdc013041a0cba2b7c15b0fd9157e2e881a3834622e229fc47503f914f6105820d199101560ad85f70026179c03b807b00e6067402a8a188a0312b45db855e84cb082c13284810a0217b42e184790a7a0ebe1d7862c8a7b083410582eb0c5614f422e86308a7b128c17c80e700a6189c13b80a10436158c60281dd09f11406280830f0c6114062e1830b087e1402282c3f714a10f16104820d07de0fb430a89690c510996132831185020c42197c07705590c46105886284cb170c029862704ee18b407a85ed04ca0cbc10582bf861e097a132c5c30c5a) (ReplayFast.packedGroup 6 0x34c5ae42cb83f207ec0648c688577274c0498a028547023c521426793e216345ab40d381a62e820d0c4a908b103b604880ed0342148c00584c5074100de0488517098200da131c06d0561087e223844d15ed0816050842704cd029605282ee83bf153416b41cf891611f420e4151872a0d5a098cb6916a611345b640df8b62309c42f40db8146005206ac2750ca9034e5238a0717160dcc2628523170e1e6450340cd86b61eda057c2350595008e01183d080eb008c248404981d2073c3558c40808309e43ba4033814213aa011c0cd0046010406d803305463414484403381b602bc06680d512120fec1b4880701a6012403a88f505ca02bc09880cd107a005c3cc8033116103560578c710092036c05780d507f6087a06ac48301aa072c06d804905ca02bc06f89a3115a20b44b682070f320eec4e68519112613a41318cab078606140b240df840a0124057848d01be0c6c18f83cf06d201d4273816502a204140d681b1067a1bd419240db81b608140bf80490bca252206dc36701a73184057c0cd01a6120c06d80d5091223ac0578933121a05fc421820501c2065418e40af81a6033447583cf0912036c0578075020e06540ef8164815f034c06688eb015e077e24180d5039502be1b283cf01b612240b280af0329033606980230082077c0ba81730576033415488428577219c15d836e819b033410241df81a6077c0bb890d129a0fec4088017019a012403a801f081e00d426285230f3224da066c419026e11ec0668536867b012440288bf11a2007c1ae80ed09820e82190c6550ca60b3c32b42bb98e224ca0efc0d3121a31c410240d381a60c8415d81df06ce066424180db01aa12240828847039604b40b7819519aa23ba190c0d30576077c1b381990906036c06a848902f205b441e83cf020a072c0968cf881a7034c15d431d8396328a15dc1df06ce041406680db03be066424482bb020e065423d8c01071e066a15dc1df057605ec07088768577077c1b380af1125077e024820502fa077c03a821f91ce0ed44e641df8332122406d8107032a11ec06684211a01034e01182a90081008e011836f01a6008c10281df012605bc18e40d38046081406982f508f6122421082b301a624340b983f911d5077e0698023040a077c23d80cd1222300449b88bf015207c436041df83be006c011820483bf008c024835d042e146c25c836f03be087c15d8713063b0bd41568d0511f50aee011836f01a60bd418f831d082a23aa10fc023040a034c0b781731219077e011836f05ea01d415940e186ce02be09681048047008c0708d0503be02bc425816f11e902be0ef80e11a0a008c057883d02f223ba057c21f063e0bd418e81df0676003c06d80d3091203846828193004605bc057870f1066169c3fc40af86f202ba10fc1df01c2341401188fb02de21520efc0e11a0a0a9c24480d308f6107406d81930046034c23d80cd1a01038601180d305ea0aac06d847b019a12246258c6d071e0654680407980f21462011c0d301be036c06680d501c20fc421588eb03be21cc01183f31239008e06981df10e60fc41908911054e0aec499834f06c6083c28c84b70046246c10f833d122d008e069891106420a9c4998363041e146427483f103be21cc0118239101624c467081551169077e069842b11d6036c244819307e20c8448880d501be033407083e508f6077c40580190422146429c84cb123a0a9c20e842f825a30e2215c32101a6036c17a831f09120c7442f82ab179e31b40ca43f181a6244448a8237101608cc48d837718260074069892f06c221f445a432181a60bd418f831d06420cec00783f1122a08c61bb823087e3034c48888430a2e148c262801b07e208e448d88b5076e24ba1f8c0d301aa037c06d80cd01c20fc466d880a87e70adc1f9852b199d0f961b282f5068a0f92098cc7106dd034e06982f502620f941a288908263034c083807502622f62214c35d0dc10fce15b8be6865319b433382f70cd1034e1f9813706de0bd424180db08f60c7c0668489063a07f40698329037210540cb40d387e604d4066813706de11ec0fe82f501aa0814241831b063e0c74362840f01a6072420ac85f0559103e408809112790fe617a848308f6117463243f397b20dbc17a8c4b05650fc6048809310150f1607783c4802701f400943e585660aec15543d58f120f6c3c343d3861e0f8c61b43c580fa1c0a1e0c86d0a4a13da1dfc05100290ef613b88e0877704a44118104875f0c0419880c719590e961e7836902ca044408243a1802e2192037c29b079e01ba008c01107c90a5e00882968173004405c439f802210d2052c01101490dd6008872886ab00441f94353802231621a8c0110e190476008811c869b00442d14347802210ba197c0110dd9021e0088086802b004400a432b80220d52138c34504e107d60ed81f4864f12bc62840f781ee1a22012c025109d0c460128952861b009440d4309804a2642176c02513190bae012887e85d3009448c42e3804a2652166c02512f90b1e0128988857b00944cc42b9804a262a027c011009d0a6624f84d4851f078c442427186960f52134c1a913250996078859e84c3066435c425387fa16ba10dc1dd120d08560e6859c841b0be42c4420b836612ca0aec47902b906462ad820e818306440c784770181)))) (q (q (q (ReplayFast.packedGroup 6 0x21c1164117802a045c0b5431b87360c6a22bc55b042d02f605e80b086af08fc22b827b06ad09fe1a283410e2107ce28681f2844b056c47641f384fe08940f9849f04dd143613f822508f2121c2864537894612743c343cb879609020a0c3950281126e0cd88b288a7126c22943ad88f20eb21d7c96113d1065e1808291075e0cc423f8982805700ac0cb444b837211dc179421f8896087c59444699642112459142e185c20f02087c371021d1046234841088cf119c3804459895611621f8c3f10e4114d6094814a834310cc0d0452b805e00521e7c3cf00d514460bb8ba28147028c61083e88a170f8c39143d387a63302283c5930a0b11dc23f8c6f05521162281cbc102ea2d1207bc0f7191913f617d82fd0f0503ae075899f0dad13de3ab81550ce5021e14a808689e70e3c12044f186260c5c18c87d689c3138457744eb95862b4c0b98a1a89c3288c0b98aca89bf0bdc0d486c4838b036c0e244d597322cd45cb8b8907e62a12078c1a901e101460288c78840b0bec10243f18f0a0be43c343dd87ba04ea114c27b0452005217bc3f10e9e1d4c17b874c89a304dc09a8240877f04b4120422984520efa1fac1fb07ea07e2265c1fb03f211e466344c198ba113a210c66104f21cda13ac42104f209d421043f187e20bf417c87f082cf067c0aa869282cb024c04b89d480d7059c0b2806b18590b062a282c0897b055434b407588ee01d2257c2350e2912a65698ae502ea2b0a1a8c6830d1903ae4cf80ea85a7055c39342c386a214d2126c2d307da01f412682c2890310ac0e981dd05ee1cd21dfc3bf04dd0c7e346848102410b3e1678155063d127e0648bd6892311ec06541a38922074c35f81a30e5d12663af81550d01105e335841686b70d340b0804e82bb052c0ae814c859f0d6c3d582cf0dcd0a66113829908551256345868d05aa0482248c6cb03461cc2027c04f029511c62388a41172a05dc5994227844e1d4c0e98738885710ac0e8857287e30fc43f9448d8f161e1c17e8720859f0b3c16a86e289130acc155848380d201da240c2d30f45070e0e1840288f701dc65b8065038911ce448806688e311c4516817f168511c60b9817514a90bc657989e515ce0bc453342f3996e01dc031819682bf0bcc0af445797ea049a18ec31d0299019e0a6834d0296121c240804f00ce1a1a0a7c31d009e053a228ca6713ca3314573415f869a052c06b815f009d08560f381e90197032c39d821481ab035413b86fe888307f41ed86a6814730cc61680a3179909d613a8664886b101c4a1432f865e065a215c75103a61cda210c66904ee1d1203ac47f090e122c03a441d8f9e1d9220dc6a105fa198a20cc01b0032274a20ac94516fa112c5bb440f95ee2bd42238af0880721ac32c866287ff19d432d81db0d010fe60478cc481d703d4075864487e30bec3f7431b87c20c6a1f2c787034e1daa1bbc9f7012228da01ccc2306ee00e21e5c231047900e656e803914450d0e170834287870abc159830710bd0b6e0ce82da86ef025c04989ce86eb006400d89d083bf147c20381de8247048c621433b86ee08f2178c371073908ae17d86b0844f07440ee87c284131e1c13c867e83fb07f435b82770fc907f613a82790d5102fe11380be804f2f64013419584f2035203cc3b3144d009e01383f907fd00ae243820880530d046224027807a00ac01481bb193a009c61883e504ba09640fc81fb018a11dc23a82f1015e0cea015c0290376069401588cb05020dd424383cb080500ae0d2803d005206ec56a8ad30056327412e825914362b7c5718ad900363392015c1a5005206ec1f84029805208ac01e8079193a065412e82590e2a00ac06f82ac805700f464e8c31110611dc0fe80c5005506561e1802880f306f40ca4029807a00a403c83f906a70d4c204c47703f50fe601e8c9d07f60b5c1f2402b80561c5419d82ad05e2037c23f888280f300f4014802b030a06f40d28ae115aa299456b835d193a286c03c8c46832b00f4014802707f20652201cb730209100603e86d687ff04141b4841e87fb0c1c654437382fe2c9a0afc15f032d06961b981a503521db206ac0d50ca10fe62438374879708ac1e543f195c62b6c1d98ae087cb1f2c01e428588fe11d420d4257850a095a1bacc3106ea1cb2130c26108122b842038ae4877b19c40aa8754808319dc1de8040869f0d4413743438b2212f4436401385a2004a05ac0e9016900461a1801084e30d3c13843d181d616ca1c6c03b00290a6616a8298816b0c5405a41e383c60e32044c4030111048e13681228797272422841d9879607641e84193865e064a1e8c1dd0e790f2e3a881d70fa50f0e115823a86071e240ee871e842b08543de4087810e0b2203ac30300e90eee10c846c875b120422e41498756048c4b4404d809a05221d4c6bb0db61b3c0fa86d4845b08b400a43798042007c54043738d9e069c36c436f86ba0d64582419f833e06a4238419f833e1b9a1adc6e50f521ec2059cc0701650c8624384790839082623f8208833f067c36e420987360c82078c0f104110d5e62183cb17c50cf617e84e281cf03ac073867c86070c0c1ff832a864b2ec45b1817116750c8620083fd06550c7e4468320863b0eb41d480b903a90c6e1f3832a85cb021c268801485af097415942bb85760a8e04b82a281a7) (ReplayFast.packedGroup 6 0x4d40ae8003012a0b3c092806700d20204547409580c6021c149850518390206040809513be20dc5604095838205143cd878d0e4a1e7413486de8103025455d406980b601a40408095076a2ae204ac1c1028a1e6c3ce86df05aa05a2040c3b5151501a61b083b5041e146428e85790a7215fc040839500d211945484081957a2afc1e4828b056a0b3a034c395028a070409e406780ce29cc1da8a7480cf019c5a489ef106e2cfa033c067076a2cf2033c361041e14742bf83b506c22d1c29f8aaa8007019c0408003159e2a545668ac700d22782040c9d914de298c5368a6900d300641ca8ce28007000c58a8b0516362c944f683c9027e0dc4662801900d1000e00189dd15422a7c54d8aa5198a00641e48361041e0dc4034c519102e14e4677400382020e540e0800316062bf4580835906e2081c1e4844d17dd000e1ca8361041e1464291851b0a3a15e427484c5097215fc09e814108ca20a41d181470006002401f88d3162e2c7c4f58497088a00d404a8371137a0a3c614406795ea2a645768ae7158a299c57980ff072a081c1e4836109ca083a014cc9d179e071c60b83f50f2a00a41f48067024e0a4c034808115e2137c569408181720bdc24086c50f7e06a414e406982ce0b3c5b88b5716ea2acc597829f089a10d2018ccb7005500b623983f4805706b420481928023020c0088129020600b4018853517ba11cc0af834d029a03441548bcf07be2ff41cc802a805b00b4041801100d206e4285849080d304a41798505092100b60418011026a27946388129005a06e45798a67030a26f404084ee805b31c40418129026a101417840118106040c0168011013232dc03b8c9d00c601a45698ae701ca101412a838f15e60364214836b024d03960cd8253032614141f44069855211ec65b80cb07c614140c9819b00d22a5c14e8ad515be09141b0857d0b0215e42908851028103665698aef15ce299c57983710a1901a60348ace81732b7c0b68acc814f0d840294099805a026465b809d958a2bdc0b88ad2813311ec39180ca810314843cc8ae680d305b45714067873e2fe2016c03100232f74041810300ee0044033802d0a0a1c8c1f0834d010e31b41ee402d802201dc0348cb70059019e041807700ca01a40318c9d196e2f740a1810303fe019c1a6814d05520f845fe829307320dec2488b5109aa2abc1a18b548023020c03b8c830336135c008808103fe0c72040cbdd07b9004608180e1070e019c00880b8805b020c03b80630922040c04080e1069a052c06c834b052600b2041cc4b17b2009c2118488810312445698b5b076a2d7203dc4a902da05ec0604031996e1cb40818071014e020c078868d074e00c4096835101320f64153812100ee03940318081076201ec1f780fb020e096404e410787b21cb409c868d047a08644bd849308ee093416487a281f704843468495093a270204ec72d071208cc06c81c3068e0c6a04cc45f082a105a018c0f10d1a020c053872d00e2048403b847b06a21224072806307b203ec018812b031e0ec403d83ef01320274266868b09fe25ec0c184ab038503ee09d8241047e0dfc1ab40f1810603c207bc2d30cc503c6090807707a6018c26b81c304aa1e8c1468b5705a223143454083814e020c34588c50e5a04a4140844b065900ae03b81b900c600aa041c0a7064603ec396813702520664038812100ee03c403481b90106141c3d1841703861cac34584a3067a138c16883c505a6106a078c12103321cb419783ab03620fac23b8c6f0f461a3418f8331082e01f41ed849d138203dc34540d996ae2cac53c8b5507e62d3a053c2a9014e1c8c0e140a786160bd405380d90e46105a06cc68d0d1603c409040a78e5a0a9412d8103014e04dc09a8422814f0c84053841f07360d541eb8296800f079c0f6848b091e07a424281070312056406c817504b611641cd8215054a1cb41eb8007039e040c195868d01960e2419f4215916e238c457889511ba230c1b181c1089205420bac47d020e121422d815903d207b40f3854b082e05d4065844682eb0564083817481b3085408380d9091607b40f38225054a001c16486f5039f073c66681b5826e06d2112c1590936041c471421582b2041c24281e908fa07ac0f681e708b6152c1d8868b082e05d417e855b042a08943304175937223f40ba893e8ab707b40f382fd05a5111e4a58447128d152e471849b915e05d445b443583821e7a19fc4351295041e6258107026e03642458007054e0b241c781eb03da079c18f849a820f041c1fd81eb179e0cfc2a5892512560ed4459454b83d607b40f3828d0a8b05b4457433f83d607b40f3890b051a22da083c11f020e312c09d81eb179e03f40f3815b11ae22bc44a88dd06e20d641ca82a703722324202820707920cfa0adc11f02b6051445383b51149056e0f581e703da0ec42a2815b120a0ed4480454583d207b40f386850f2d14fe1ca8464882b10545af8b59088e2d72122cad3152e0914571419f81b630b20c5c4b1035e062a060c53f16962f64096854516622b445568a77028a03045a6854b076e2d0a060c4b307ea03040cf454b8a7e2d2c5ec8ad1025a0d9c59c854b04ba117c0e1454b8a8a2cc40338179145d15166388b4b0a7f2d341da8ad08a7b04d4013450d881a10a224fcbbb076a2ef2116c9c902d7)) (q (ReplayFast.packedGroup 6 0xf603783e8805b0ca401686b305f21ada012c2d30cb900160028bd2803b00140f1400b800a030a004c4b5000b002c002800904660ae2002c005001225ba005c009134e233c1da89ac8013027c18b83130012002c00d801d004a00f402a88210122088416c88890a9e007c4434055807a027c025c137189500f6004801d007a20240bc880e807b0024005801b062e0c4c0ac4025803a0024005801b191600f428c80910126202404f82210ff6200c3ff80e5104d0076004809f004a007418483fb007a024c174403d8012002c00d831706262ffc645401d846a0072012c237003b001400e88150012002c00d809f062e0c4c1fd89130126052a00ec0050012002c00d83170626024416c854d0a3e085c1b08974801700144a78311046a204c005800901220c5c18987b30a65002600488490012027c153801d0622255c0058533097601840ba88f2803b09741884009813e002415380250502001442687cd0012051c13d8024801300140018025109a08d40018005109a0094004823310b5002600187f702ca214c004801d012e210200ec09f062a0c5c3cc851909d214e4144806100b620ec5e68185031a012a004c31706260b6418a83170a92153429c851f101a0a1a002c009000a04f425b8519003a00f41848799061900f60048005007a04f2002c009000a027c02a80e3133a0a9c42d40e380aa001404f80e3058e0a9c01240e38f6a00f600e82590079015600e800900aa049c4d34055803a002404f8319062e0c4c09383fb124e024c071401d82b6002600e8009001614bc29380548013007412c8009007b12dc28c803d0a5214c418c831510e20cdc123403d85ba2612004c01d04b20c6418a8317023e0874101800900020cd410b85190a4a092411c8818803b0c6418b831105c60d84092820f0a3212dc09f821d05d60074099803c824b0c44186836110ba047a005c259024a2592002c00b0a76149c002805586221ed40af895e801700143d3806100162122025c9bd1061002e04f8311009623ca002c319062a0c5c02a8289050e0014005405586320c5c29d84bb0a4e147c101821d066a1c1a005c00b0672015410e40cf832e11dc067404b979e012c04f8319062a0c5c18982a902e105d604f804b179e0c6418a8317062605c61538cc317c61f9c13e87d4819f11d4067415f823e08e4409415b92be22a44b2413d8f6a047c41040e3827a0b6419a82c50a9101861e4806101c5049e09387f482b302440a5c19d05b104963dd8950813f056404f815f0249027e0ac814b02b6027a092c1590296027c092815b92ca25642ac825912a104960ac812502b6000c42b415b82b226d40a5801b02b605d2092c14b013e05ec00d8171104e060c04f801b02e204944d6417b82f6000c4304183847226fa0bdc09f06c6064417f415f82be00640a5809f02b605c40bac25912fd05c61b1817082bf006404f89ad02be049404b89bf18e224b20b8c45705fd059600c801b0fed057e18b831317fe1ba209ec319062e0c4c16c85490a9a12dc28f813c82b713243dd415984ba052e188814b013e0b8c001802517ca146429287bb04b60b320a5c09f05c60bb418882ff0aba147c5f280030049051e14884f0828305542c8413f86320c5c111413d8e0e0872092c31706260492093cbf10f6904960ef874a813f272c47282bd013e0ed4092409f92f225ac04f882b057a000c01881270a3212dc3da82391389049e00d8212813f0c6418b8021043a12dc28c809f12d5049611989c4823f0c6418b87a4822731bc1c0807a804701cc0684007800e008a067ccad0522033a035c06b186504360b28708820f06ac250410183a21f42059c07305fa077405983d081ff01f425382d114b103ee05f82c281e304a413f810481a328fc0688a45148e0ed450e40e58af213a408640d181a21c3c4e940d1948e287406883b5148903466388a4706c2165c29184c500320384508801f006a0a8c51840b982ae1f3a04ec113009d001e068809d11660564457800702de20d204ec09d070602e4068811f013a0dc40c481eb03ce2004669839c81a302741c1815902b502e609a83fb036d027606880b9013a229206cc4bd0f2d02760ac809c8173235c63888b7017222cc4178544817306d405c40d1800e03440da894310b205640b9890081a302e40ac80d1108a242c0b788ec81a3047c0a280d1107e05cc47440d1823e07ac0f681e703e205e43c78187107102e641a88b702f222ca04ec1b51132226c08f81eb03da079c0c383b08107020c55d8135141231c45d98129151a2c140a28cf509da0ee427a859104b22e9a04cc27b195d02560e08150810f1af4414408188c6104203dc34708b901d600c839080cf06c4013403180ce29345308361042e14742bf803114aa285c524839508ca097452d4067949a006403389d680d3103404b84c280cf28a40338a5f076a2982033c23914aa00c653083b7145100b617e822a8053097411e4011881e087c23440038022120c001401181060044018820b182e040c12d82a900ee32dc016825d00c600a416784d100f60272031c08708fe121c1cd8074805332dc01481350272132c364832506d6018c2818429112e0982031caef02ce2d5a014cc9d048231c426583ca80070044041803105562f3c0e3820b182e040c03b805b00c601940148c710252) (ReplayFast.packedGroup 6 0xacc1578bd9029e0c745ee829500aa310c01440b58906009c05a8c4b047e07545ee826b029902d663880b198962f6420f407980f20002057c3ad022502ae15a86948123281c0488037076a2792048c00317b202bc055823313fe281c09b8a0313ca04b44ed89fd08320d8410b8519096e13a404840af871e2f62055ca0113ca0edc503403788ce09645c280370006034201bcab715e600dc5ad8ba10036084c28e857f0a3215e41b08b8f08ce02ac2c88ba3028a0884543403788ce000c0688b8500362e845cd82130a3215e40578a0504b22e3c5798ab7028200da057cb85000603440be8ba315e6178c5438ba10036084c28c857908ce09645c78583156d02ae12e8259173e2e3c6738ba081232f9c49882b502860242050c0ab014231c45b040ab87720002050c003170605e4525409981960d6c0e1409597960362049c4b3071606cc08240818002030c090400984f60022038c6a704ea024c03981a900b501be13a81fd0046024a033c9f313f6000c4f189f106ea084c28e857f00ce27e4226846113ea0edc12c89f680cf09741db89f680c30bd4205402383ba008a02ac10900ce0d04097405187ee05aa012c02501ed011e0138c170e1e011c09a812b04161e540fc82cb03f60314063847708ea1b0c0e5805100c202bc02a82cf05322bda028c13503f2031c0fd84770d8604ac3878051008d01865b78095000101460288bd115c9014623c84b1029a059c0284055963a0ed45e0405187662c9a023c00303fe2a4c0188bc3176a006c013813502722df404f8bc480870aec133400981f60d3a002c273008e0ccc0208c91000a1e0c13c867a800b09cc02383330082015438f80e701420024187850b0d36097c205845f18de00cc29b8425085a1d841f381e1017e0d3c04c804301ae1d6c2da83a30efa0fb42008004801309cc023833300aa1c7c073867d00821e2424b83330e3e32443c484fd01420c0c030826d00a21d6c0588205002a079402284d307b20f54004818b09ae1abc36b40618142090c626855709b6329c36b405584e6011c199804104f2196c02486810666039c2518427014207741028c0d09f20f6c26980330aa20834323824305a20144172867880931c8c1f38104808f09cc023865b0cea01242528c5b0a16010433e80331922069c22a867a808f09cc13c80470486218c12f876b0e3e0c1c0ab80550f05011e13c8273008e01043b5871f094a03cc0ab8c910f06028402a80610f120c3c28583e5006607dc055850f0a2601c42ca8509055a0acc14183d907c20f9c1738081017e0e0c11d4061817202dc626405584be0c3c0fa8788808f09dc1398c9b12f6316c1938863018a032423b847508f200cc0378055016a08640b580bb008e11b43c0871d00c21d9a023c5410a8e154c28a80470e3231343b740bb878e0ea205ac26f04ae08ea02ac6d50ed21dcc02381f304de143c02a877a80df09cc1938033061609dc385806f05de060436880b50ee20a0c160404984e6196c33a868107fe02ec12180bd0616326c4bd83270c8e031423a80330092143c28985430a12313433d806f05de2eac33c40bd848619d432d80e90d02010433e824f05fa02f433d40bb84e6218c05d8040817b19d432d868107fe109c62685570aa214542d08c11076e114a05dc6750cb609b412f872d061e0c1c34081f50cf502d63bc841d0e3502b6056836106b22cf2056c08306ba2d22052c0a5166e05fc06040a582e6144203ec367085d01260778106806700cc3c38c1709f600cc3c380b504e600cc3c38c5b00f900ce39080330f1601243b1837d0cfd01261918033091a01243ae80590cfd01260198c5d00f900ce1918209014a1db40198049087a0fc439081d71815029633f8033086631743ae84c70ada3052024c4c109f500ce3b18721064614dc024876d04121a6c21881d10f0a035401940498e421b640f783230a6e0c3c0d281bd01aa03fc024805b0efe0fc464e82910862029204dc5650ac6133c602809b017602b203ec0e10f161c8427d807d016b0a04000407d8eda1f3c28984d90db2076c074867f04ee1ddc0f9870b0efe1e1403e82fb017a02d2070c7210eda1e2c3c384370cfd035636c80730e41027e1ae809e819f09cc27940cd844e10ac0d1826503a20774379407597362e741da8aee80030334067800114422bec00d807516262c34587835d06d2042456d809f0bc629aa067c241019b00045108c7115d605e456d4075800228845868afb003601d43878b0f080e322c0bb851b159212e406780f1019a29aa000c0d51626000403ac9e7161a2bec37480e30a462c3c2628c7115b601d407040d58002279c5888b0d01aa2c3c6388c6d15b629ac04b801f014e2bea06ac0e300032c343878b0f0a7a2b6c06a8c4b025629ac57d87130aee13a40728001021e06140c38bcf15910396586853d15b60354625812b14d61c3c5878afb0e2615ec29082131621035629e80d5162503860708a6a81c70e0c12040d5819e000c51040cf82fa2b6a061c709021a0dda04fc38518fe322a04ac4b30596059a049c19501a9024616780f9063d01be18080ce80c3055c0fa405b80c2016c12e8a3680c328ec5198a3d06c2016c51b8259146a0e4c50a8a31089a054404a83c102160b840df8a2b05be0dd451c8869095e217a02dca3d076e286a02ac5430775))) (q (q (ReplayFast.packedGroup 6 0xefa004c005061e0eb43918c4b07c20da4285800304b20034004811b023204a408a819f079e1e5404a802503360ec40e8830480131c8c1b483e1061e0eb40068c6f1896142c0a6800907120e04116827b0d1a0f6414087a304e61a2c347852d046a06641ee400d868e0e6c1954009861e0eb40a68723189631bc2858c170f2a12b40d6840b18e204d40038013045a0b3c52b83af02d20064108851902e615e45548b410b0629c2002c003000a040c0088027001a070c004820b00410036081801d00ee02640658015022a0032004c017004e008c0048011000a040c00181c3041607e40fd80c5018e11d40e58029005604ec1a9838d02ce00f402d817f008d00ae0e1802b19ae0152015c25300560fa413181168053070c0fc80c503f611d40e58061182e0bd412d839b019a094c1a981190655005e0138023001200440028103000604e40968099003a082c1a9816700b6019c00b802901422db453d8ab104260e5428c810b0af204c42c1825b16c900a60018020804f008c0048011000a040c00180d1004e04e4096809100522e1c5ae83f9151100a600180d1000a040c00880090046009c09c8091025a00a40508b5307f22a0a014c00302720244096825904660de402180a7156a29fc5c0894116fd009e00180d1006e009c09583b51726034c12c802f0a560dfc0318554804f00dc1da8b8716ba2a2400d809f00e9008e008800518e204a409a80230027024401b83b50025008e0088003000a040c0048c710252026460b820b035a008c0bf8027019a0bd46244027802200140948103013206b41058c710012000c0e380a317ee318c24f40238052008612e8c488013001413984d100220014081802102561c3c0048099179100260028021071a09cc0818003182e082c0fc806f018a031c0648009099500860088005020600840678023182e02640e180cb022a01dc0068014804709cc001806f17ba070c03081f9099608a406280c70192002612d803d00120a6c158402184e60084279809100ae1a4c3278353025a2f22010c3b716b9004e041883715110046002800300220c2c12e825b0025003606d800c8027004c0108001001600a41d98b03154a2c2c1b0801b041e0e5408585190af2074c60f4021800231c409c80410996100c13c81d880270084233401180160014001801301a22a645738af1072a006c109810b0a32146c24b8011088615e429284b90042119c01b825915d2092c2c8807f15da1be42028c2910de0db4026402198e204e4096803908a1004e00580050206000c00982591892000410588790196076421e838f005a0ecc58f401385660ab41e686f90416032c21e801301be0a8400781c480270144019400d82c210ec1954005801a001462580130042000c157402180da16c45fb811d009d004e009800d1896000c5ec80c1006202940b983b51749004e0068c4b00260084001800517ba008c60b844105ae11c2009c00d000a04141a28013004301941ed80dc801b312c0018bd9001a0b5c000401f943e284c1b08086803b057409483f4801b002c13983b317920dcc014400b800600840058c711649002e029836f004e2c141008021144e27b400b8c470a3213a40058acf01e229bc07e801f10de26f465c8cc5030a0114046804b003a003401f8aa68017289c00581771651002e1ec836f004e2c145138c470a46131428c84e900a60804010819913da005c46d805d14de03f400f886f137a32e41d08035093a06141f78045011602340258413001a1664553803f00150176110802080a70084513805301e22b3c0b98af480a70dbc0138b0513da33a4537404b80be017458a8bf7159d008658d802713da289c5718017004229bc1c884c50a46012a010c02116122b8c029807d080a289c01389ed011e014c1198b0502de2b3c017801705b60ad411883c304e20d9405f812d0245014e5138b05004e27b41bf802f011e005c592840d01560b6a010c02713da014c0108b2480a7289c01389ed15c6005c1b78068804f2c6c5828a270036009c29e8ae3025604e4537809f1649012e28b8b0480432c1400c802116520d8c10b8523098a0e5c6388ae28043008400c804b15c62c6c04b839700a612fc2628335096e148c6688517056e289c1538b1480e308bc1c0404184e601c4279804080f3198c13c873c80ef003c04e4065804613ea030c3a7000900b613c802c80ab15c40bc816d145900ce1fb89c88053222c03c8a24802731740ae84e707e900163968c1709ba008c227846b05aa00a40aa853700aa00cc0cc865b00e60014009867914ae008c01981bb090632dc0a440558e5a305c011844f0066012c1c18199005206ec26e853708d603ac0aa82d50cb6086c0398681187610e40448678806700a40aa8023006601540a98675182e137432d846f08d501560a986810f2a19d2014c023006600a43ad872d0cde09e423581a905aa22042b28563099e301438b805501661264280810109ed0156014875b0cde008c019872d04f211ac44082d5035203d438b8cb7016601cc24c80d103a2026c03084f68053305c396402380521cb425881fb189600a4396846b035e0ef402a802300ee32dc0328093182e137428582850932072417e864909ed008e014846b00aa01cc01180d1093207440d084f680ab00a438b81550cb500a662580b50162) (ReplayFast.packedGroup 3 0x31c409a800702e600442708ac7015a03b44f04001800a003c0cf843f0012002c001801f00320c3c00d8b01153602a4010800104b22be40bc817315aa2b1c638806d16062bf41ac82e08037006c085839507262a8c54e80a904b20004010c079039a108200cca9915ce0e541af401798ae0012009c19b09d50046054807303a21bc432680590dbd00260028009057e001418783ad0e460024008814d18de312c1f083690006004c00b8381003200ec1c6822d017e0ff41a440198e46312c120801782720cea009c30f18de1c8c62583e106d20d1c1958c5f0d3609440098c71027201040404013845a1b22008cc4b0256)) (q (ReplayFast.packedGroup 2 0x24285800300020054003800b18e20032005c00500120c3c39183e1002a001c63781030a16000c005800d810a01ac0b1801280170c3c63783ad0e460f84094813500e22fcc006400782061e542568c71025201ec11780ae8003001421f80090016000c00f8019002e0c3c1d6800f033e00043ca84ad035a) (ReplayFast.packedGroup 1 0x140248009000a142c00181030002007403b819f0e460f841a6812902220e940094001800a0c3c637872307c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16904 : (runProg 6 (evenMask 217) (s16904,get4 s16904 0) p16904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h56 h70 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u86 (R u82 (R u70 Z1108 70) 82) 86)
  have u94 := (R u86 (R u82 (R u70 Z1119 70) 82) 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s16904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5974 u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6832 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3062 127),(R Z4240 u20 20)⟩,⟨⟨(R u79 Z550 79),Z6272,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z7344 u94 94),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,(R u127 Z3254 127),(R (R Z4783 u20 20) u72 72)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6438,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2375 106),(R (R Z7527 u88 88) u98 98),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3572,(R Z5034 u76 76)⟩,⟨⟨(R u26 (R Z1310 u18 18) 26),Z6616,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2645,(R (R Z7689 u94 94) u98 98),Z2645,Z2645⟩,Z3816,(R Z5302 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6019,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1789 u36 36),(R Z7088 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z3122 u108 108),Z4484⟩,⟨⟨(R u15 Z622 15),(R (R Z6330 u85 85) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2135,(R (R (R Z7406 u85 85) u88 88) u108 108),Z2135,Z2135⟩,(R u63 Z3271 63),(R Z4858 u72 72)⟩,⟨⟨(R Z965 u81 81),(R Z6476 u108 108),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7562 u88 88) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3639,(R (R Z5071 u20 20) u78 78)⟩,⟨⟨Z1401,(R Z6668 u118 118),Z1401,Z1401⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z7730 u94 94) u118 118),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3873,Z5458⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6123,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R Z7121 u94 94),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,Z3182,Z4716⟩,⟨⟨(R u15 Z737 15),(R Z6368 u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2212,(R (R Z7486 u85 85) u118 118),Z2212,Z2212⟩,Z3352,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨(R Z1048 u22 22),(R Z6520 u94 94),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2525 113),(R Z7607 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3718,(R Z5166 u78 78)⟩,⟨⟨Z1452,(R Z6704 u118 118),Z1452,Z1452⟩,⟨(R u56 Z2884 56),(R Z7847 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4004 u72 72),Z5704⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z6163 u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1978,(R Z7172 u118 118),Z1978,Z1978⟩,(R (R Z3229 u94 94) u118 118),(R (R Z4756 u72 72) u78 78)⟩,⟨⟨(R u79 Z757 79),(R (R Z6396 u88 88) u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2300,(R Z7509 u88 88),Z2300,Z2300⟩,Z3463,(R Z4955 u76 76)⟩,⟨⟨Z1280,(R Z6560 u98 98),Z1280,Z1280⟩,⟨(R u49 Z2547 49),(R Z7645 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3758,(R Z5254 u20 20)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R Z6793 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u106 Z2997 106),(R Z4116 u76 76),Z5831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5983,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6846 u98 98) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3086,Z4340⟩,⟨⟨(R u79 Z557 79),Z6283,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2105 u42 42),(R (R Z7351 u94 94) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3258 127),(R Z4807 u72 72)⟩,⟨⟨Z934,Z6448,Z934,Z934⟩,⟨(R u102 Z2382 102),(R (R Z7537 u88 88) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3613,(R Z5046 u76 76)⟩,⟨⟨Z1364,Z6631,Z1364,Z1364⟩,⟨(R u100 Z2683 100),(R Z7701 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3830,(R Z5309 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6026,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u100 Z1798 100),(R Z7094 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z3128 63),Z4532⟩,⟨⟨Z690,(R (R Z6344 u85 85) u118 118),Z690,Z690⟩,⟨(R u106 Z2181 106),(R (R Z7418 u85 85) u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3291 127),(R Z4882 u72 72)⟩,⟨⟨(R u82 Z998 82),Z6484,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2478,(R (R Z7566 u88 88) u118 118),Z2478,Z2478⟩,Z3645,(R Z5098 u78 78)⟩,⟨⟨(R u26 Z1410 26),(R Z6680 u108 108),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 Z2847 127),(R Z7751 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3878,Z5495⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z6131 u98 98),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1893 u38 38),(R Z7127 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3195,(R (R Z4736 u72 72) u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z6378 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2238 u108 108),(R Z7494 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3417,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨Z1154,(R (R Z6528 u94 94) u118 118),Z1154,Z1154⟩,⟨(R u113 Z2530 113),(R Z7630 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3725,(R Z5179 u78 78)⟩,⟨⟨(R Z1496 u94 94),(R Z6710 u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u49 Z2932 49),(R Z4032 u72 72),Z5738⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z6238 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z2024,(R (R Z7310 u88 88) u98 98),Z2024,Z2024⟩,(R u63 Z3237 63),(R (R Z4764 u72 72) u78 78)⟩,⟨⟨(R u15 Z761 15),Z6402,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2339,(R (R Z7514 u88 88) u94 94),Z2339,Z2339⟩,Z3498,(R Z4965 u76 76)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z6566 u98 98),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7669,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3762,(R Z5263 u20 20)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6801 u88 88) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z3013 u90 90),(R (R Z4124 u20 20) u78 78),Z5855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5988 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z7057 u94 94),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,Z3093,Z4368⟩,⟨⟨Z580,Z6290,Z580,Z580⟩,⟨(R u106 Z2110 106),Z7392,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3263 127),(R Z4827 u72 72)⟩,⟨⟨Z948,(R Z6456 u98 98),Z948,Z948⟩,⟨Z2401,(R (R Z7550 u88 88) u118 118),Z2401,Z2401⟩,Z3617,(R Z5052 u76 76)⟩,⟨⟨Z1389,Z6643,Z1389,Z1389⟩,⟨(R Z2695 u120 120),(R Z7715 u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3854,Z5439⟩⟩,⟨⟨⟨Z141,Z6107,Z141,Z141⟩,⟨Z1817,(R Z7107 u94 94),Z1817,Z1817⟩,(R u127 Z3153 127),Z4552⟩,⟨⟨(R Z695 u6 6),(R Z6352 u88 88),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z7427 u85 85),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,(R u127 Z3297 127),(R Z4894 u72 72)⟩,⟨⟨Z1005,Z6490,Z1005,Z1005⟩,⟨(R Z2503 u108 108),Z7577,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3665,(R Z5126 u78 78)⟩,⟨⟨Z1429,(R Z6686 u108 108),Z1429,Z1429⟩,⟨(R Z2855 u120 120),(R (R Z7762 u98 98) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3883,Z5504⟩⟩,⟨⟨⟨(R u79 Z344 79),Z6144,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u102 Z1900 102),Z7155,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3200,(R (R Z4743 u72 72) u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z6384 u88 88) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2249,(R Z7500 u88 88),Z2249,Z2249⟩,Z3437,(R (R Z4929 u20 20) u76 76)⟩,⟨⟨(R Z1180 u88 88),(R Z6539 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2535 113),(R Z7635 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3733,(R Z5189 u78 78)⟩,⟨⟨(R u26 Z1506 26),Z6736,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2953 113),(R (R Z4052 u76 76) u78 78),Z5748⟩⟩,⟨⟨⟨Z459,Z6246,Z459,Z459⟩,⟨Z2029,(R Z7327 u108 108),Z2029,Z2029⟩,(R u63 Z3244 63),(R (R Z4771 u20 20) u72 72)⟩,⟨⟨(R u15 Z765 15),(R Z6410 u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2345,(R (R Z7518 u88 88) u94 94),Z2345,Z2345⟩,Z3517,(R Z4998 u76 76)⟩,⟨⟨(R u26 Z1292 26),Z6588,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2598 49),(R Z7678 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3767,(R Z5286 u20 20)⟩,⟨⟨Z1617,(R Z6818 u94 94),Z1617,Z1617⟩,(R u63 Z3037 63),(R Z4168 u78 78),Z5868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5999,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1765,(R Z7082 u88 88),Z1765,Z1765⟩,Z3112,Z4448⟩,⟨⟨Z586,(R Z6298 u85 85),Z586,Z586⟩,⟨(R u106 Z2116 106),(R (R (R Z7400 u85 85) u88 88) u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3267 63),(R Z4851 u72 72)⟩,⟨⟨Z952,Z6467,Z952,Z952⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7558 u88 88) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3632,(R (R Z5062 u20 20) u78 78)⟩,⟨⟨Z1394,Z6651,Z1394,Z1394⟩,⟨(R u113 Z2738 113),(R (R Z7723 u94 94) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3863,Z5449⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z6118,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u100 Z1863 100),Z7112,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u127 Z3164 127),Z4676⟩,⟨⟨(R u15 Z730 15),(R (R Z6360 u88 88) u94 94),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2192,(R (R Z7450 u85 85) u98 98),Z2192,Z2192⟩,Z3320,(R Z4903 u72 72)⟩,⟨⟨(R u82 Z1012 82),(R Z6500 u94 94),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u49 Z2511 49),(R Z7587 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3697,(R Z5136 u78 78)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),Z6698,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u56 Z2878 56),(R (R Z7825 u108 108) u118 118),(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R (R Z3980 u72 72) u78 78),Z5628⟩⟩,⟨⟨⟨(R Z377 u6 6),Z6158,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R Z7165 u108 108) u118 118),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,(R (R Z3225 u94 94) u118 118),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u79 Z752 79),(R Z6391 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z7504 u88 88),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3456,(R (R Z4935 u20 20) u76 76)⟩,⟨⟨Z1235,(R Z6555 u98 98),Z1235,Z1235⟩,⟨(R u49 Z2542 49),(R Z7639 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3742,(R Z5211 u20 20)⟩,⟨⟨(R u26 Z1513 26),(R Z6765 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,Z2965,(R Z4080 u76 76),Z5826⟩⟩,⟨⟨⟨Z512,(R Z6256 u98 98),Z512,Z512⟩,⟨(R u56 Z2050 56),(R Z7332 u94 94),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u127 Z3250 127),(R (R Z4778 u20 20) u72 72)⟩,⟨⟨(R u79 Z794 79),(R Z6430 u108 108),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2352,(R (R Z7523 u88 88) u98 98),Z2352,Z2352⟩,Z3525,(R Z5010 u76 76)⟩,⟨⟨(R u26 Z1300 26),Z6599,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2624 113),Z7684,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3794,(R Z5291 u20 20)⟩,⟨⟨(R (R Z1653 u88 88) u94 94),Z6825,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R u127 Z3051 127),(R Z4196 u20 20),Z5960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5975 u88 88),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6834 u94 94) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3063 127),(R Z4248 u20 20)⟩,⟨⟨(R u79 Z551 79),(R Z6276 u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2083,(R Z7346 u94 94),Z2083,Z2083⟩,(R u127 Z3255 127),(R Z4800 u72 72)⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z6440,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z2376 102),(R (R Z7528 u88 88) u98 98),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3575,(R Z5035 u76 76)⟩,⟨⟨(R u26 (R Z1314 u18 18) 26),Z6620,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2647,(R (R Z7690 u94 94) u98 98),Z2647,Z2647⟩,Z3823,(R Z5303 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6020,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1791,(R (R Z7090 u88 88) u108 108),Z1791,Z1791⟩,(R Z3123 u108 108),Z4496⟩,⟨⟨(R u79 Z656 79),(R Z6336 u85 85),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z2168 106),(R (R Z7407 u85 85) u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 (R u56 Z3272 56) 63),(R Z4877 u72 72)⟩,⟨⟨(R Z966 u81 81),Z6480,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2454,(R Z7563 u88 88),Z2454,Z2454⟩,Z3641,(R Z5089 u78 78)⟩,⟨⟨Z1404,Z6672,Z1404,Z1404⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z7731 u94 94),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3874,Z5460⟩⟩,⟨⟨⟨Z300,Z6124,Z300,Z300⟩,⟨Z1871,(R (R Z7123 u94 94) u108 108),Z1871,Z1871⟩,Z3185,Z4720⟩,⟨⟨(R u15 Z741 15),(R Z6370 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2214,(R Z7489 u88 88),Z2214,Z2214⟩,Z3357,(R (R Z4915 u76 76) u78 78)⟩,⟨⟨Z1129,(R Z6522 u94 94),Z1129,Z1129⟩,⟨(R u113 Z2526 113),Z7617,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3719,(R Z5167 u78 78)⟩,⟨⟨Z1470,Z6706,Z1470,Z1470⟩,⟨Z2912,(R (R Z7848 u108 108) u118 118),Z2912,Z2912⟩,(R Z4008 u72 72),Z5707⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z6164 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1993,(R (R Z7293 u85 85) u88 88),Z1993,Z1993⟩,(R u63 Z3232 63),(R (R Z4757 u72 72) u78 78)⟩,⟨⟨Z758,(R Z6398 u88 88),Z758,Z758⟩,⟨Z2318,(R (R Z7510 u88 88) u118 118),Z2318,Z2318⟩,Z3464,(R Z4960 u76 76)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R (R Z6562 u98 98) u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z7647 u98 98) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3759,(R Z5256 u20 20)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R Z6794 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u106 Z3003 106),(R Z4117 u76 76),Z5833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5984,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6864 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3087,Z4348⟩,⟨⟨Z567,Z6284,Z567,Z567⟩,⟨(R Z2107 u42 42),(R Z7359 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3259 127),(R Z4809 u72 72)⟩,⟨⟨(R Z939 u20 20),(R Z6450 u94 94),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z7543 u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3614,(R Z5047 u76 76)⟩,⟨⟨Z1366,(R Z6635 u108 108),Z1366,Z1366⟩,⟨(R u100 Z2687 100),(R (R Z7703 u94 94) u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3831,(R Z5312 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6027,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u100 Z1799 100),Z7095,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z3140 63),Z4536⟩,⟨⟨(R Z692 u6 6),(R Z6346 u85 85),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z7420 u85 85),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R u127 Z3293 127),(R Z4889 u72 72)⟩,⟨⟨(R u82 Z999 82),(R Z6486 u118 118),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2479,(R Z7567 u94 94),Z2479,Z2479⟩,Z3647,(R Z5100 u78 78)⟩,⟨⟨Z1413,(R (R Z6682 u108 108) u118 118),Z1413,Z1413⟩,⟨(R u127 Z2849 127),(R (R Z7752 u98 98) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3879,Z5497⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z6132 u98 98),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1894 u38 38),(R Z7130 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3196,(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z6380 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2240 u108 108),(R (R Z7496 u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3420,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨(R (R Z1176 u85 85) u88 88),(R Z6530 u94 94),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u113 Z2531 113),Z7631,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3726,(R Z5183 u78 78)⟩,⟨⟨(R (R Z1497 u85 85) u94 94),(R Z6711 u118 118),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u113 Z2943 113),(R Z4036 u72 72),Z5739⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z6240 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2025,(R Z7313 u88 88),Z2025,Z2025⟩,(R u63 Z3239 63),(R (R Z4766 u72 72) u78 78)⟩,⟨⟨(R u15 Z762 15),Z6404,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2342,(R (R Z7515 u88 88) u94 94),Z2342,Z2342⟩,Z3500,(R Z4980 u76 76)⟩,⟨⟨(R Z1287 u81 81),(R Z6567 u98 98),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2594,Z7670,Z2594,Z2594⟩,Z3763,(R Z5264 u20 20)⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),(R Z6802 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3018,(R Z4140 u78 78),Z5856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5991 u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7068 u85 85) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3094,Z4424⟩,⟨⟨Z581,Z6292,Z581,Z581⟩,⟨(R u106 Z2112 106),(R Z7397 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3264,(R Z4836 u72 72)⟩,⟨⟨Z949,Z6459,Z949,Z949⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7551 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3618,(R Z5053 u76 76)⟩,⟨⟨Z1390,Z6644,Z1390,Z1390⟩,⟨(R u49 Z2706 49),(R (R Z7716 u94 94) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3858,Z5441⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6108,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u100 Z1850 100),(R Z7108 u98 98),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u127 Z3154 127),Z4636⟩,⟨⟨(R Z696 u6 6),(R Z6354 u88 88),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z7429 u85 85) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R u127 Z3300 127),(R Z4897 u72 72)⟩,⟨⟨Z1006,Z6492,Z1006,Z1006⟩,⟨(R Z2505 u108 108),(R Z7581 u94 94),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3666,(R Z5127 u78 78)⟩,⟨⟨Z1438,Z6692,Z1438,Z1438⟩,⟨(R u56 Z2871 56),(R (R Z7766 u98 98) u118 118),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3885,Z5505⟩⟩,⟨⟨⟨(R u79 Z346 79),Z6147,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u102 Z1905 102),(R Z7156 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3201,(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R u79 Z749 79),(R Z6387 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2252,(R (R Z7501 u88 88) u94 94),Z2252,Z2252⟩,Z3451,(R (R Z4931 u20 20) u76 76)⟩,⟨⟨(R u56 Z1191 56),(R Z6543 u98 98),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u113 Z2537 113),(R Z7636 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3735,(R Z5192 u78 78)⟩,⟨⟨(R u26 Z1507 26),(R Z6737 u94 94),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2956 113),(R Z4064 u76 76),Z5749⟩⟩,⟨⟨⟨(R u26 Z471 26),Z6248,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z2030,Z7329,Z2030,Z2030⟩,(R u63 Z3247 63),(R (R Z4772 u20 20) u72 72)⟩,⟨⟨(R u15 Z766 15),(R Z6411 u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2347,(R (R Z7519 u88 88) u94 94),Z2347,Z2347⟩,Z3519,(R Z5001 u76 76)⟩,⟨⟨(R u26 Z1294 26),Z6592,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2607 49),(R Z7679 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3773,(R Z5287 u20 20)⟩,⟨⟨Z1629,(R Z6819 u98 98),Z1629,Z1629⟩,(R u127 Z3045 127),(R Z4176 u78 78),Z5871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6003,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1786 u36 36),(R Z7083 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3118 u108 108),Z4464⟩,⟨⟨Z588,(R Z6302 u85 85),Z588,Z588⟩,⟨(R u106 Z2119 106),(R (R (R Z7401 u85 85) u88 88) u98 98),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3268 63),(R Z4853 u72 72)⟩,⟨⟨Z953,Z6468,Z953,Z953⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7559 u88 88) u108 108) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3633,(R (R Z5065 u20 20) u78 78)⟩,⟨⟨(R u26 Z1395 26),Z6660,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7724 u94 94) u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3864,Z5450⟩⟩,⟨⟨⟨(R u100 Z177 100),Z6119,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z7114,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,(R u127 Z3165 127),Z4680⟩,⟨⟨(R u15 Z731 15),(R (R Z6362 u88 88) u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2193,(R (R (R Z7451 u85 85) u98 98) u118 118),Z2193,Z2193⟩,Z3324,(R (R (R Z4904 u20 20) u76 76) u78 78)⟩,⟨⟨(R Z1021 u88 88),(R (R Z6514 u94 94) u108 108),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u49 Z2514 49),(R (R Z7592 u98 98) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3699,(R Z5137 u78 78)⟩,⟨⟨(R (R Z1444 u76 76) u90 90),Z6700,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u56 Z2880 56),Z7831,(R u56 Z2880 56),(R u56 Z2880 56)⟩,(R (R Z3984 u20 20) u72 72),Z5639⟩⟩,⟨⟨⟨Z406,Z6159,Z406,Z406⟩,⟨(R u102 (R u70 Z1959 70) 102),Z7169,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,(R Z3226 u94 94),(R (R (R Z4751 u20 20) u72 72) u78 78)⟩,⟨⟨(R u79 Z753 79),(R (R Z6393 u88 88) u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7505 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3458,(R (R Z4936 u20 20) u76 76)⟩,⟨⟨(R u26 Z1236 26),(R Z6556 u98 98),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2543 49),(R Z7640 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3745,(R Z5218 u20 20)⟩,⟨⟨Z1516,(R Z6768 u94 94),Z1516,Z1516⟩,(R u26 Z2978 26),(R Z4092 u76 76),Z5827⟩⟩,⟨⟨⟨(R u15 Z518 15),Z6260,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z7336,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,(R u127 Z3251 127),(R (R Z4779 u20 20) u72 72)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),(R Z6432 u108 108),(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z2358,(R (R Z7524 u88 88) u98 98),Z2358,Z2358⟩,Z3543,(R Z5030 u76 76)⟩,⟨⟨(R u26 Z1301 26),Z6600,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2632 113),(R Z7685 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3799,(R Z5298 u20 20)⟩,⟨⟨(R (R Z1654 u88 88) u94 94),(R Z6827 u118 118),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u127 Z3056 127),(R Z4208 u20 20),Z5967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5976 u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6836 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3071,(R Z4252 u20 20)⟩,⟨⟨(R u79 Z555 79),Z6280,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2095,(R Z7349 u94 94),Z2095,Z2095⟩,(R u127 Z3256 127),(R Z4801 u72 72)⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R Z6442 u118 118),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨Z2377,(R (R (R Z7529 u88 88) u98 98) u118 118),Z2377,Z2377⟩,Z3589,(R Z5042 u76 76)⟩,⟨⟨Z1341,(R Z6623 u118 118),Z1341,Z1341⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7694 u94 94) u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3828,(R Z5305 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6022 u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u100 Z1796 100),(R Z7092 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z3124,Z4512⟩,⟨⟨(R u79 Z657 79),(R Z6338 u85 85),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z2169 106),(R (R Z7408 u85 85) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 (R u56 Z3273 56) 63),(R Z4878 u72 72)⟩,⟨⟨(R Z967 u81 81),Z6482,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2465,(R (R Z7564 u88 88) u118 118),Z2465,Z2465⟩,Z3642,(R Z5090 u78 78)⟩,⟨⟨(R u26 Z1406 26),(R Z6678 u108 108),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 Z2826 63),(R (R Z7732 u94 94) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3875,Z5462⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z6126 u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1886,(R Z7125 u94 94),Z1886,Z1886⟩,Z3186,(R (R (R Z4733 u72 72) u76 76) u78 78)⟩,⟨⟨(R u79 Z742 79),(R Z6372 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2236 u108 108),(R (R Z7490 u88 88) u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3359,(R (R Z4916 u76 76) u78 78)⟩,⟨⟨Z1130,(R Z6524 u94 94),Z1130,Z1130⟩,⟨(R u113 Z2527 113),(R Z7624 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3722,(R Z5168 u78 78)⟩,⟨⟨(R (R Z1494 u85 85) u94 94),Z6707,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2920 49),(R Z7852 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4020 u72 72),Z5726⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6166,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2002,(R Z7308 u88 88),Z2002,Z2002⟩,(R u63 Z3234 63),(R (R Z4760 u72 72) u78 78)⟩,⟨⟨(R u15 Z759 15),(R Z6399 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2319,(R Z7511 u88 88),Z2319,Z2319⟩,Z3465,(R Z4962 u76 76)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R Z6563 u98 98) u118 118),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 Z2569 113),Z7660,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3760,(R Z5260 u20 20)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6795 u88 88) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u106 Z3005 106),(R Z4119 u76 76),Z5834⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5986 u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6875 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3091,Z4356⟩,⟨⟨Z576,(R Z6286 u118 118),Z576,Z576⟩,⟨(R Z2108 u42 42),(R (R Z7360 u98 98) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3260 127),(R Z4811 u72 72)⟩,⟨⟨(R Z940 u20 20),(R Z6452 u94 94),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z2388 102),(R (R Z7547 u88 88) u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3615,(R Z5049 u76 76)⟩,⟨⟨Z1369,Z6639,Z1369,Z1369⟩,⟨Z2688,(R Z7708 u94 94),Z2688,Z2688⟩,Z3832,Z5431⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6028,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u100 Z1800 100),Z7100,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3151 127),Z4540⟩,⟨⟨(R Z693 u6 6),(R Z6348 u85 85),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z7422 u85 85),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u127 Z3294 127),(R Z4890 u72 72)⟩,⟨⟨(R u82 Z1000 82),(R Z6487 u118 118),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2501 u108 108),Z7571,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3661,(R Z5101 u78 78)⟩,⟨⟨Z1425,(R (R Z6683 u108 108) u118 118),Z1425,Z1425⟩,⟨(R u127 Z2850 127),(R (R Z7760 u98 98) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3880,Z5499⟩⟩,⟨⟨⟨(R u15 Z320 15),Z6135,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1896 u38 38),(R Z7136 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3197,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R Z6382 u88 88) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2241,(R Z7497 u88 88),Z2241,Z2241⟩,Z3433,(R (R Z4922 u20 20) u76 76)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z6532 u94 94),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u113 Z2532 113),(R Z7632 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3729,(R Z5185 u78 78)⟩,⟨⟨(R u26 Z1501 26),(R Z6712 u118 118),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2946 113),(R Z4044 u72 72),Z5741⟩⟩,⟨⟨⟨(R u65 Z452 65),Z6242,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z2027,(R Z7316 u88 88),Z2027,Z2027⟩,(R u63 Z3241 63),(R (R Z4767 u72 72) u78 78)⟩,⟨⟨(R u15 Z763 15),(R Z6406 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2343,(R (R Z7516 u88 88) u94 94),Z2343,Z2343⟩,Z3501,(R Z4989 u76 76)⟩,⟨⟨(R u26 Z1289 26),(R Z6568 u98 98),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u49 Z2596 49),(R Z7671 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3764,(R Z5266 u20 20)⟩,⟨⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6804 u88 88) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3024 63),(R Z4148 u78 78),Z5859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z5995,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7070 u85 85),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z3096,Z4428⟩,⟨⟨Z583,(R (R Z6294 u85 85) u88 88),Z583,Z583⟩,⟨(R u106 Z2113 106),(R (R Z7398 u85 85) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3265 63),(R Z4837 u72 72)⟩,⟨⟨Z950,Z6460,Z950,Z950⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7555 u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3619,(R Z5056 u76 76)⟩,⟨⟨Z1392,(R Z6647 u118 118),Z1392,Z1392⟩,⟨(R u49 Z2707 49),(R Z7717 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3860,Z5442⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6114 u88 88),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u100 Z1851 100),Z7110,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u127 Z3162 127),Z4644⟩,⟨⟨(R Z697 u6 6),(R Z6356 u88 88),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z2189,(R (R (R Z7434 u85 85) u94 94) u98 98),Z2189,Z2189⟩,Z3317,(R Z4899 u72 72)⟩,⟨⟨(R u82 Z1010 82),(R (R Z6494 u94 94) u98 98),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u49 Z2509 49),(R Z7584 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3668,(R Z5133 u78 78)⟩,⟨⟨(R (R Z1441 u76 76) u90 90),(R Z6695 u118 118),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u56 Z2872 56),(R (R Z7768 u98 98) u118 118),(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3886,Z5508⟩⟩,⟨⟨⟨Z359,(R Z6152 u108 108),Z359,Z359⟩,⟨Z1911,Z7157,Z1911,Z1911⟩,Z3203,(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z6388 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2261,(R (R Z7502 u88 88) u98 98),Z2261,Z2261⟩,Z3452,(R (R Z4932 u20 20) u76 76)⟩,⟨⟨(R u56 Z1192 56),(R Z6544 u98 98),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7637 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3739,(R Z5209 u20 20)⟩,⟨⟨Z1510,Z6741,Z1510,Z1510⟩,(R u113 Z2958 113),(R Z4072 u76 76),Z5823⟩⟩,⟨⟨⟨(R Z481 u42 42),(R Z6250 u94 94),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u56 Z2038 56),(R Z7330 u118 118),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u127 Z3248 127),(R (R Z4773 u20 20) u72 72)⟩,⟨⟨(R u15 Z767 15),(R Z6412 u98 98),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2348,(R (R (R Z7520 u88 88) u94 94) u118 118),Z2348,Z2348⟩,Z3521,(R Z5006 u76 76)⟩,⟨⟨(R u26 Z1295 26),(R Z6595 u118 118),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2610 49),(R (R Z7680 u108 108) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3774,(R Z5288 u20 20)⟩,⟨⟨Z1630,Z6821,Z1630,Z1630⟩,(R u127 Z3049 127),(R Z4184 u78 78),Z5942⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z6010 u108 108),Z88,Z88⟩,⟨(R Z1787 u36 36),(R (R Z7084 u88 88) u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z3120 u108 108),Z4468⟩,⟨⟨Z590,(R (R Z6306 u85 85) u94 94),Z590,Z590⟩,⟨Z2122,(R (R Z7403 u85 85) u88 88),Z2122,Z2122⟩,(R u63 (R u56 Z3269 56) 63),(R Z4855 u72 72)⟩,⟨⟨Z960,Z6472,Z960,Z960⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7560 u88 88) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3635,(R (R Z5067 u20 20) u78 78)⟩,⟨⟨(R u26 Z1397 26),Z6663,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7725 u94 94) u108 108) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3866,Z5452⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z6120,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R Z7116 u118 118),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,(R u127 Z3166 127),Z4692⟩,⟨⟨(R u15 Z732 15),(R (R Z6363 u88 88) u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2199,(R Z7476 u85 85),Z2199,Z2199⟩,Z3326,(R (R Z4906 u76 76) u78 78)⟩,⟨⟨(R Z1045 u22 22),(R (R Z6516 u94 94) u108 108),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u49 Z2518 49),(R Z7594 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3703,(R Z5144 u78 78)⟩,⟨⟨(R (R Z1446 u76 76) u90 90),(R Z6702 u118 118),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u56 Z2881 56),(R Z7832 u118 118),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z3992 u72 72),Z5662⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6160,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u102 (R u70 Z1965 70) 102),(R Z7170 u118 118),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,(R (R Z3227 u94 94) u118 118),(R (R Z4753 u72 72) u78 78)⟩,⟨⟨(R u79 Z754 79),(R (R Z6394 u88 88) u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z7507 u88 88) u108 108),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3460,(R Z4953 u76 76)⟩,⟨⟨Z1273,(R Z6558 u98 98),Z1273,Z1273⟩,⟨(R u49 Z2544 49),(R (R Z7641 u94 94) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3746,(R Z5220 u20 20)⟩,⟨⟨(R u26 Z1519 26),(R (R Z6779 u85 85) u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R Z2986 u42 42),(R Z4100 u76 76),Z5828⟩⟩,⟨⟨⟨(R u15 Z519 15),Z6264,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z2058 102),(R Z7338 u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 Z3252 127),(R (R Z4780 u20 20) u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6434,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2364,(R (R Z7525 u88 88) u98 98),Z2364,Z2364⟩,Z3563,(R Z5031 u76 76)⟩,⟨⟨(R u26 Z1304 26),Z6603,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2634 113),(R Z7687 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3810,(R Z5299 u20 20)⟩,⟨⟨(R (R Z1656 u88 88) u94 94),(R (R Z6829 u94 94) u98 98),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u127 Z3057 127),(R Z4224 u20 20),Z5968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5980,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6837 u94 94) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3085,Z4328⟩,⟨⟨(R u79 Z556 79),Z6282,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2104 u42 42),(R Z7350 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3257 127),(R Z4802 u72 72)⟩,⟨⟨Z917,(R Z6444 u118 118),Z917,Z917⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7534 u88 88) u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3595,(R Z5043 u76 76)⟩,⟨⟨Z1343,(R Z6624 u118 118),Z1343,Z1343⟩,⟨Z2682,(R (R (R Z7695 u94 94) u98 98) u118 118),Z2682,Z2682⟩,Z3829,(R Z5308 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6023 u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u100 Z1797 100),(R (R Z7093 u88 88) u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u63 Z3127 63),Z4524⟩,⟨⟨(R u79 Z660 79),(R (R Z6342 u85 85) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z2172 106),(R (R (R Z7409 u85 85) u88 88) u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3274 63),(R Z4881 u72 72)⟩,⟨⟨(R Z969 u81 81),Z6483,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2477,(R Z7565 u88 88),Z2477,Z2477⟩,Z3644,(R Z5091 u78 78)⟩,⟨⟨(R u26 Z1407 26),(R Z6679 u108 108),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 Z2846 127),(R (R Z7746 u98 98) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3876,Z5463⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6128 u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1892 u38 38),(R (R Z7126 u94 94) u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3194,(R (R (R Z4734 u20 20) u72 72) u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z6376 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2237 u108 108),(R (R Z7491 u88 88) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3395,(R (R Z4917 u76 76) u78 78)⟩,⟨⟨Z1141,(R (R Z6526 u94 94) u118 118),Z1141,Z1141⟩,⟨(R u113 Z2528 113),Z7627,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3724,(R Z5178 u78 78)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),Z6708,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u49 Z2921 49),(R Z4028 u72 72),Z5727⟩⟩,⟨⟨⟨(R u65 Z440 65),Z6168,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z2016,(R (R Z7309 u88 88) u94 94),Z2016,Z2016⟩,(R u63 Z3235 63),(R (R Z4763 u72 72) u78 78)⟩,⟨⟨(R u15 Z760 15),(R Z6400 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2321,(R (R (R Z7512 u88 88) u94 94) u98 98),Z2321,Z2321⟩,Z3467,(R Z4964 u76 76)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R (R Z6564 u98 98) u118 118),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7668 u108 108),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3761,(R Z5262 u20 20)⟩,⟨⟨(R u127 (R u79 Z1589 79) 127),(R Z6799 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u106 Z3008 106),(R Z4120 u76 76),Z5853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5987 u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z6876 u108 108) u118 118),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,Z3092,Z4364⟩,⟨⟨Z579,(R Z6288 u118 118),Z579,Z579⟩,⟨Z2109,(R (R Z7390 u108 108) u118 118),Z2109,Z2109⟩,(R u127 Z3261 127),(R Z4812 u72 72)⟩,⟨⟨(R Z941 u20 20),(R Z6454 u98 98),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7549 u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3616,(R Z5050 u76 76)⟩,⟨⟨Z1388,Z6640,Z1388,Z1388⟩,⟨(R u100 Z2693 100),(R Z7709 u94 94),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3847,Z5432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6106,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u100 Z1801 100),Z7106,(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u127 Z3152 127),Z4548⟩,⟨⟨Z694,(R Z6350 u88 88),Z694,Z694⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z7423 u85 85) u94 94),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R u127 Z3296 127),(R Z4892 u72 72)⟩,⟨⟨Z1004,(R Z6488 u118 118),Z1004,Z1004⟩,⟨(R Z2502 u108 108),(R Z7573 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3663,(R Z5115 u78 78)⟩,⟨⟨Z1427,(R (R Z6684 u108 108) u118 118),Z1427,Z1427⟩,⟨(R u127 Z2852 127),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3881,Z5502⟩⟩,⟨⟨⟨(R u79 Z343 79),Z6143,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u102 Z1899 102),(R Z7153 u108 108),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3199,(R (R Z4740 u72 72) u76 76)⟩,⟨⟨(R u79 Z747 79),(R (R Z6383 u88 88) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2248,(R (R Z7499 u88 88) u118 118),Z2248,Z2248⟩,Z3434,(R (R Z4926 u20 20) u76 76)⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z6535 u98 98),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u113 Z2534 113),(R Z7634 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3732,(R Z5188 u78 78)⟩,⟨⟨Z1503,(R Z6734 u88 88),Z1503,Z1503⟩,(R u113 Z2947 113),(R Z4048 u72 72),Z5746⟩⟩,⟨⟨⟨Z455,Z6244,Z455,Z455⟩,⟨Z2028,(R (R Z7318 u88 88) u118 118),Z2028,Z2028⟩,(R u63 Z3242 63),(R (R Z4769 u20 20) u72 72)⟩,⟨⟨(R u15 Z764 15),(R Z6408 u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2344,(R (R (R Z7517 u88 88) u94 94) u108 108),Z2344,Z2344⟩,Z3505,(R Z4996 u76 76)⟩,⟨⟨(R u26 Z1291 26),(R Z6583 u108 108),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u49 Z2597 49),Z7672,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3765,(R Z5267 u20 20)⟩,⟨⟨Z1606,(R Z6816 u118 118),Z1606,Z1606⟩,(R u63 Z3025 63),(R Z4160 u78 78),Z5864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5996,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7081 u85 85),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z3097,Z4440⟩,⟨⟨Z585,(R (R Z6296 u85 85) u88 88),Z585,Z585⟩,⟨(R u106 Z2115 106),(R (R Z7399 u85 85) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 (R u56 Z3266 56) 63),(R Z4838 u72 72)⟩,⟨⟨Z951,Z6464,Z951,Z951⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7557 u88 88) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3620,(R (R Z5058 u20 20) u78 78)⟩,⟨⟨Z1393,(R Z6648 u118 118),Z1393,Z1393⟩,⟨(R u49 Z2719 49),(R Z7719 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3861,Z5443⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z6116 u88 88),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u100 Z1854 100),Z7111,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z3163 127),Z4648⟩,⟨⟨(R u15 Z726 15),(R (R Z6358 u88 88) u94 94),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2191,(R (R Z7441 u85 85) u94 94),Z2191,Z2191⟩,Z3318,(R Z4900 u72 72)⟩,⟨⟨(R u82 Z1011 82),(R (R Z6496 u94 94) u98 98),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u49 Z2510 49),(R Z7585 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3684,(R Z5134 u78 78)⟩,⟨⟨(R Z1442 u90 90),(R Z6696 u118 118),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u56 Z2875 56),(R Z7824 u108 108),(R u56 Z2875 56),(R u56 Z2875 56)⟩,(R (R Z3976 u72 72) u76 76),Z5606⟩⟩,⟨⟨⟨Z372,Z6155,Z372,Z372⟩,⟨(R Z1923 u69 69),(R Z7164 u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z3224 u118 118),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z6390 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7503 u88 88),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3454,(R (R Z4933 u20 20) u76 76)⟩,⟨⟨(R u56 Z1202 56),(R Z6547 u98 98),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2541,(R (R Z7638 u94 94) u108 108),Z2541,Z2541⟩,Z3741,(R Z5210 u20 20)⟩,⟨⟨(R u26 Z1512 26),Z6747,(R u26 Z1512 26),(R u26 Z1512 26)⟩,Z2961,(R Z4076 u76 76),Z5824⟩⟩,⟨⟨⟨(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R Z6252 u94 94),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R u56 Z2040 56),Z7331,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u127 Z3249 127),(R (R Z4776 u20 20) u72 72)⟩,⟨⟨(R u15 Z768 15),Z6416,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2351,(R (R Z7521 u88 88) u94 94),Z2351,Z2351⟩,Z3524,(R Z5008 u76 76)⟩,⟨⟨(R u26 Z1298 26),(R Z6596 u118 118),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2623 113),(R Z7683 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3793,(R Z5290 u20 20)⟩,⟨⟨Z1631,Z6822,Z1631,Z1631⟩,(R u127 Z3050 127),(R Z4188 u78 78),Z5959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6016,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1788 u36 36),(R (R Z7085 u88 88) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3121 u108 108),Z4472⟩,⟨⟨(R u15 Z621 15),(R (R Z6310 u85 85) u98 98),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2125,(R (R Z7405 u85 85) u88 88),Z2125,Z2125⟩,(R u63 Z3270 63),(R Z4857 u72 72)⟩,⟨⟨(R Z964 u81 81),(R Z6474 u108 108),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7561 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3637,(R (R Z5069 u20 20) u78 78)⟩,⟨⟨(R u26 Z1398 26),Z6664,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2806,(R Z7727 u94 94),Z2806,Z2806⟩,Z3868,Z5453⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6122,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R Z7118 u94 94) u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,Z3177,Z4696⟩,⟨⟨(R u15 Z734 15),(R (R Z6364 u88 88) u98 98),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2203,(R (R Z7480 u85 85) u108 108),Z2203,Z2203⟩,Z3351,(R (R Z4909 u76 76) u78 78)⟩,⟨⟨(R Z1046 u22 22),(R Z6518 u94 94),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2524 49),(R (R Z7595 u98 98) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3716,(R Z5147 u78 78)⟩,⟨⟨Z1447,(R Z6703 u118 118),Z1447,Z1447⟩,⟨(R u56 Z2883 56),(R (R Z7846 u108 108) u118 118),(R u56 Z2883 56),(R u56 Z2883 56)⟩,(R Z4000 u72 72),Z5701⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z6162 u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z7171,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,(R (R Z3228 u94 94) u118 118),(R (R Z4755 u72 72) u78 78)⟩,⟨⟨(R u79 Z755 79),(R (R Z6395 u88 88) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2295,(R Z7508 u88 88),Z2295,Z2295⟩,Z3462,(R Z4954 u76 76)⟩,⟨⟨Z1277,(R Z6559 u98 98),Z1277,Z1277⟩,⟨(R u49 Z2546 49),(R Z7642 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3756,(R Z5221 u20 20)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6791 u85 85) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u106 Z2994 106),(R Z4108 u76 76),Z5830⟩⟩,⟨⟨⟨(R u15 Z531 15),Z6267,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z2061 100),(R (R Z7343 u94 94) u98 98),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u127 Z3253 127),(R (R Z4782 u20 20) u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6436,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R Z7526 u88 88) u98 98) u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3564,(R Z5032 u76 76)⟩,⟨⟨(R u26 Z1307 26),Z6615,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2636 113),(R (R Z7688 u94 94) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3813,(R Z5301 u20 20)⟩,⟨⟨(R Z1657 u88 88),(R Z6830 u94 94),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z3061 127),(R Z4232 u20 20),(R Z5971 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16904 ok16904)
