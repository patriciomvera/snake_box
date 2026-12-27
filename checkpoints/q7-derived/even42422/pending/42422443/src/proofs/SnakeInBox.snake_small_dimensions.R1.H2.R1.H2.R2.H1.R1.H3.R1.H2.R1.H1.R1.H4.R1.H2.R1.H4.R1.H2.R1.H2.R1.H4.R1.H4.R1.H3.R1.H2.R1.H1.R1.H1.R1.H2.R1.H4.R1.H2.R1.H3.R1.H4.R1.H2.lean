import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s32306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 8117513246216660074546) (lf 57349)) (node (lf 57727649128485) (lf 116555749425176) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315628107) (lf 990896932388569124) (lf 7315628107) (lf 7315628107)) (node (lf 16577650871) (lf 7748461250260765179916) (lf 16577650871) (lf 16577650871))) (node (node (lf 9740061028098481635332) (lf 107212853608476) (lf 891820485338775620) (lf 9740061028098481635332)) (node (lf 62126769446953) (lf 7084369471799921393704) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116066455) (lf 891813887665029176) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007679) (lf 7453286336677250744356) (lf 1007679) (lf 1007679))) (node (node (lf 10182981046451145162756) (lf 117653515730960) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35737953558553) (lf 7822284278442500816950) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 7231754255613330292744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 7305757421183091310630) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 1117010363385823248) (lf 1319067) (lf 1319067)) (node (lf 139101174472861) (lf 860278797419986952) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314408036) (lf 7305757404690416893960) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359055) (lf 882808885621522480) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597575) (lf 107212852920336) (lf 7453367412465659838520) (lf 1597575)) (node (lf 101166412513416) (lf 8043537106642709839900) (lf 101166412513416) (lf 101166412513416)) (node (lf 102157552558725185994768402) (lf 891803992060379174) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905708437688) (lf 7748524300655548481548) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11476885643) (lf 954870335600754742) (lf 909835983359918150) (lf 11476885643)) (node (lf 1089971177395601554) (lf 981877083783938088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104575551798932480008470554) (lf 909834889686761540) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067569) (lf 7748479277853414228004) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 783718697226534928) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 9150539925943575281722) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 738665112927502344) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 91266713714726) (lf 3195179) (lf 3195179))) (node (node (lf 4362346513) (lf 85769423388696) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268288176160) (lf 909801897895477256) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990771) (lf 8117477194329896861704) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 990900775847247920) (lf 3359067) (lf 3359067)))) (node (node (node (lf 565253) (lf 138546787147792) (lf 8117513249515194957880) (lf 565253)) (node (lf 12684976293) (lf 7084387479601361141788) (lf 12684976293) (lf 12684976293)) (node (lf 8929206032956583854226) (lf 105015708942384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846250171) (lf 1098955282677858316) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723147) (lf 105560633008192) (lf 990907373722501202) (lf 5301723147)) (node (lf 466981) (lf 7084369475098456277038) (lf 466981) (lf 466981)) (node (lf 1810525) (lf 108858631249990) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 7748542328248197529636) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 981880382318559248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 963875880890449984) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274567) (lf 6936741458422261956616) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 828755797172748330) (lf 3359035) (lf 3359035))) (node (node (lf 15369281669) (lf 95662746484760) (lf 15369281669) (lf 15369281669)) (node (lf 1663171) (lf 860285394758287372) (lf 1663171) (lf 1663171)) (node (lf 2007157) (lf 7748371178268217606156) (lf 2007157) (lf 2007157)) (node (lf 3228009) (lf 134148204068912) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9597689991) (lf 117660831105048) (lf 891816087292264508) (lf 9597689991)) (node (lf 96218744414351) (lf 8043735265026314502172) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820741) (lf 860288695843356722) (lf 6241820741) (lf 6241820741)) (node (lf 139105067049149) (lf 9002776810074652622884) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 188435) (lf 1117010368419266646) (lf 188435) (lf 188435)) (node (lf 101717107859607) (lf 864786793483468846) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 120953259155548) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 828753594659766310) (lf 3375377) (lf 3375377))) (node (node (lf 121508719730829) (lf 105558351282192) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026781) (lf 136347495825486) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196222757368004648) (lf 7453286321284087955464) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260741) (lf 882803388063301680) (lf 3260741) (lf 3260741))) (node (node (lf 8486285992611741450374) (lf 981886979388424216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630405) (lf 860278799299035172) (lf 1630405) (lf 1630405)) (node (lf 1117027414004498644) (lf 891789696731316236) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3424627) (lf 7748515314347014651954) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286727) (lf 3539325) (lf 990889781804892210) (lf 286727)) (node (lf 31339370061833) (lf 1117010363385823256) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241689613) (lf 105014367191076) (lf 6241689613) (lf 6241689613)) (node (lf 8121147497) (lf 9002839847275296391180) (lf 8121147497) (lf 8121147497))) (node (node (lf 11342520453) (lf 1116999921246863400) (lf 909834884116725828) (lf 11342520453)) (node (lf 11216124826914795094032) (lf 7822257249148155150376) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135254360244374) (lf 105015709368376) (lf 135254360244374) (lf 135254360244374)) (node (lf 2105591) (lf 801730900873592868) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 138546786795536) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 100063074959414) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 8117197971152999383048) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 7305793449980110340134) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 136347495825424) (lf 1269911) (lf 1269911)) (node (lf 532543) (lf 105012487651336) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 846751503716155400) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 990895278289027120) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 107214597963792) (lf 882806689282687032) (lf 1335443)) (node (lf 10994520702000933650442) (lf 6715398554930970476572) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605092925651) (lf 1098983323579875366) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615707) (lf 7748542315054057996300) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 1135014320695902262) (lf 990900776652734534) (lf 1155085)) (node (lf 3825623077) (lf 7896161319033439420456) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439179) (lf 107759119401023) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969217) (lf 9002857874867945439268) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959644179) (lf 954855485616750608) (lf 3959644179) (lf 3959644179)) (node (lf 1116998273120780456) (lf 1135009369001164858) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852630117) (lf 6789149491433807593480) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 882798990016774186) (lf 3506479) (lf 3506479))) (node (node (lf 303139) (lf 819747494782369816) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 990866691188293640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7718199347) (lf 945830695786921992) (lf 7718199347) (lf 7718199347)) (node (lf 3490139) (lf 990902974870536240) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 95668450738200) (lf 990893080339775544) (lf 13221568645)) (node (lf 12617859236) (lf 9150422815860589019164) (lf 12617859236) (lf 12617859236)) (node (lf 7852433491) (lf 107758515421232) (lf 7852433491) (lf 7852433491)) (node (lf 68727329366109) (lf 7231871364596804927524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222791) (lf 116561319460942) (lf 1098993765584797778) (lf 11745222791)) (node (lf 7852236837) (lf 9297978763947629002798) (lf 7852236837) (lf 7852236837)) (node (lf 68725718605853) (lf 1098987168514957382) (lf 68725718605853) (lf 68725718605853)) (node (lf 3350935) (lf 9002920925262728740900) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569883) (lf 864791188308672528) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 9150566950839874437184) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911047) (lf 846751500763267080) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 7453367404769078444074) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 95665028186136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369674949) (lf 891817738975625228) (lf 15369674949) (lf 15369674949)) (node (lf 8389566549) (lf 747674507178983436) (lf 8389566549) (lf 8389566549)) (node (lf 3178861) (lf 7305739413381651562546) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208351879) (lf 138551552344088) (lf 909830486070214716) (lf 11208351879)) (node (lf 855780147877691534) (lf 981870488190664732) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 891810589130145842) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664395965) (lf 882795691481890852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5570453523) (lf 1135026965952036954) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 1116988373153202222) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 12818677864) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 945847186716229670) (lf 3522833) (lf 3522833))) (node (node (lf 990895282651873420) (lf 105560632983568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860061) (lf 981901274516242516) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 801715507710803976) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 97863514603568) (lf 3211591) (lf 3211591))) (node (node (lf 26940786663461) (lf 105558351282200) (lf 26940786663461) (lf 26940786663461)) (node (lf 13289160840) (lf 105014366699556) (lf 13289160840) (lf 13289160840)) (node (lf 8121147479) (lf 76972793659404) (lf 8121147479) (lf 8121147479)) (node (lf 3277173) (lf 9002893911361545863218) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1098976173398786098) (lf 1106053)) (node (lf 101716168335525) (lf 136347495825432) (lf 101716168335525) (lf 101716168335525)) (node (lf 1495254456089477132) (lf 860280998456541222) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8658034793) (lf 846753703007846412) (lf 8658034793) (lf 8658034793))) (node (node (lf 5033271307) (lf 864786796906020910) (lf 9002956971651933814852) (lf 5033271307)) (node (lf 7717969971) (lf 864783492666884136) (lf 7717969971) (lf 7717969971)) (node (lf 8120885273) (lf 891817742196850748) (lf 8120885273) (lf 8120885273)) (node (lf 2056431) (lf 7305739405685070168100) (lf 2056431) (lf 2056431))) (node (node (lf 14429642887) (lf 837755296490422288) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 1135007169977909302) (lf 3825541145) (lf 3825541145)) (node (lf 1892547) (lf 738665108900970504) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 8117459196424061763622) (lf 3260709) (lf 3260709))) (node (node (lf 1564823) (lf 783712100156669976) (lf 1564823) (lf 1564823)) (node (lf 1581247) (lf 828737104602660872) (lf 1581247) (lf 1581247)) (node (lf 62129856946281) (lf 7748515291257270468616) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 891820483057057840) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 116561319460880) (lf 891813888269008952) (lf 872488965)) (node (lf 11745452171) (lf 7822203199355556839452) (lf 11745452171) (lf 11745452171)) (node (lf 133604958691475) (lf 860290894329774122) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255135803) (lf 9002920912068589207564) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946296333) (lf 102262098124858) (lf 8117513259410799607882) (lf 1946296333)) (node (lf 499763) (lf 9298113868637915480104) (lf 499763) (lf 499763)) (node (lf 121510733373595) (lf 107759388057668) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 8117450188125295378468) (lf 2105593) (lf 2105593))) (node (node (lf 10537361547) (lf 1116985074618007568) (lf 10537361547) (lf 10537361547)) (node (lf 136352328261800) (lf 105560633098304) (lf 136352328261800) (lf 136352328261800)) (node (lf 7852564517) (lf 7748380183268449107976) (lf 7852564517) (lf 7852564517)) (node (lf 3375413) (lf 1098971775351783466) (lf 3375413) (lf 3375413))) (node (node (lf 1351843) (lf 954855485616750616) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 74774039224328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443662547) (lf 1098953083654569992) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 990907372917112880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 882795696314450053) (lf 102259078152216) (lf 1098979471933669432) (lf 882795696314450053)) (node (lf 12617810060) (lf 8043645193033766928412) (lf 12617810060) (lf 12617810060)) (node (lf 5704933445) (lf 115461539381296) (lf 5704933445) (lf 5704933445)) (node (lf 114852675792889672658419804) (lf 747687705345048612) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26940249612297) (lf 138551552344142) (lf 1098999263142969436) (lf 26940249612297)) (node (lf 1499191) (lf 8043618181331607306286) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 111057922941002) (lf 8389369885) (lf 8389369885)) (node (lf 3227913) (lf 990882084955062308) (lf 3227913) (lf 3227913))) (node (node (lf 6241624093) (lf 1116992771199516688) (lf 6241624093) (lf 6241624093)) (node (lf 138001260044443) (lf 9298276011418640646208) (lf 138001260044443) (lf 138001260044443)) (node (lf 15503777959) (lf 945830694041813000) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 909820590197129258) (lf 3440961) (lf 3440961))) (node (node (lf 127005338443943) (lf 954863182198259736) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504854511682) (lf 945832893937762316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104664576213) (lf 747674510937079820) (lf 139104664576213) (lf 139104664576213)) (node (lf 3285391) (lf 9002839868166017318962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 9002956967253887303740) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 9298275991627431346204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960574963908) (lf 105015306682418) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153060609606779068) (lf 990882084149395492) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161240211) (lf 85763786211344) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9298113871936450363438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17181671584) (lf 134153237332076) (lf 17181671584) (lf 17181671584)) (node (lf 3293461) (lf 1098969576328527910) (lf 3293461) (lf 3293461))) (node (node (lf 270351) (lf 119852807864336) (lf 270351) (lf 270351)) (node (lf 8389107741) (lf 1117010363386036310) (lf 8389107741) (lf 8389107741)) (node (lf 16040943787) (lf 7305739390291907379208) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 882806686598234160) (lf 3342663) (lf 3342663))) (node (node (lf 31339370061863) (lf 105560632983576) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314768011) (lf 882810541331480612) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712130803) (lf 7231925394598193938444) (lf 16712130803) (lf 16712130803)) (node (lf 3424633) (lf 891810589734125618) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 10938941456) (lf 846777891995222072) (lf 1597573)) (node (lf 828755251310133384) (lf 6862945485923151052828) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12322920488879339913230) (lf 860290894061338662) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303956283577) (lf 882782499758440460) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11476770955) (lf 981891932828155950) (lf 107759388131396) (lf 11476770955)) (node (lf 133602945163411) (lf 864783494948585512) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248285167640) (lf 1098983325056270396) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1958079) (lf 9002839860469435924516) (lf 1958079) (lf 1958079))) (node (node (lf 3825410057) (lf 981870486713761808) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023593) (lf 864793390553235514) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 7231862342004387381256) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 945847188192903206) (lf 3211559) (lf 3211559))) (node (node (lf 2214830097) (lf 85767141687320) (lf 2214830097) (lf 2214830097)) (node (lf 1581121) (lf 882780300131205128) (lf 1581121) (lf 1581121)) (node (lf 13577312605488510992432) (lf 9002893888271801679880) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3211609) (lf 107759387836464) (lf 3211609) (lf 3211609)))) (node (node (node (lf 106501) (lf 13087146000) (lf 8117477220718175928376) (lf 106501)) (node (lf 15771984011) (lf 9297942725255005323292) (lf 15771984011) (lf 15771984011)) (node (lf 133605361344659) (lf 105014769811498) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980598971) (lf 990868890815528972) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771370446980) (lf 963877535526600768) (lf 990902975944425546) (lf 85771370446980)) (node (lf 958515) (lf 9298140890235679752232) (lf 958515) (lf 958515)) (node (lf 990912328639266970) (lf 945864786217418822) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3187075) (lf 7453376408669798318116) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 864786790262095888) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 8043735284817523802176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15369543845) (lf 9002758780282980319240) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 801734199408476202) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 1134999473395925016) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 738667311078342668) (lf 614467) (lf 614467)) (node (lf 16846315731) (lf 6567779557548658819084) (lf 16846315731) (lf 16846315731)) (node (lf 3309923) (lf 120953259130928) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617319431) (lf 13086867480) (lf 8117450201319434911804) (lf 2617319431)) (node (lf 61026049810471) (lf 954848888547295260) (lf 61026049810471) (lf 61026049810471)) (node (lf 761941) (lf 7248273456) (lf 761941) (lf 761941)) (node (lf 114852565098911132447113276) (lf 7453250307880231714852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10035244966473436872716) (lf 1117009268907638868) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93696104730989123407757334) (lf 864786791201767470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 115455969452114) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 1098968476817358884) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730843) (lf 981886979388424208) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 1117009263874179150) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642281) (lf 1098953083654111240) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 93465736970282) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 1135007169977434136) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 105012756578316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104664461525) (lf 801717702841729036) (lf 139104664461525) (lf 139104664461525)) (node (lf 3457393) (lf 846774593728774194) (lf 3457393) (lf 3457393)))) (node (node (node (lf 22541666230281) (lf 107212853329948) (lf 103361341620284) (lf 22541666230281)) (node (lf 35737416622097) (lf 7822203205952626606120) (lf 35737416622097) (lf 35737416622097)) (node (lf 1761367) (lf 846777891391242296) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 6789203550022498926628) (lf 1056887) (lf 1056887))) (node (node (lf 237593) (lf 102258473893904) (lf 237593) (lf 237593)) (node (lf 3825655849) (lf 9298140893534214635566) (lf 3825655849) (lf 3825655849)) (node (lf 876647) (lf 630578717843881992) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 7231952430489609371686) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 116555749425168) (lf 188431) (lf 188431)) (node (lf 12685107357) (lf 860264503768612872) (lf 12685107357) (lf 12685107357)) (node (lf 1126030764498567338) (lf 828737105206640648) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293515) (lf 990893079265738800) (lf 3293515) (lf 3293515))) (node (node (lf 57728185999399) (lf 7516831768) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 909832139095752740) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880279) (lf 6936804511016068513804) (lf 16577880279) (lf 16577880279)) (node (lf 3187075) (lf 8117477217419641045042) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 945853785262669874) (lf 155653)) (node (lf 31338833158153) (lf 1117009263874179096) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738765) (lf 990882084351082532) (lf 6241738765) (lf 6241738765)) (node (lf 9150697582724241866934) (lf 8117396131735627300876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9740061028098951421958) (lf 1116999920441557020) (lf 7748542345840383574084) (lf 9740061028098951421958)) (node (lf 62125695639569) (lf 9150404808059149271080) (lf 62125695639569) (lf 62125695639569)) (node (lf 135254360342726) (lf 945860937456959544) (lf 135254360342726) (lf 135254360342726)) (node (lf 974959) (lf 7748434241857140441124) (lf 974959) (lf 974959))) (node (node (lf 1237015) (lf 119852807421968) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 864791191529979958) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 7305541231908302716936) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 846767996390572070) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 1135024762163740688) (lf 1319063) (lf 1319063)) (node (lf 16980091037) (lf 747672311309844488) (lf 16980091037) (lf 16980091037)) (node (lf 1957999) (lf 7453331357280361742344) (lf 1957999) (lf 1957999)) (node (lf 3408207) (lf 891816085010481200) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1204363) (lf 95668450738192) (lf 7748515317645549535288) (lf 1204363)) (node (lf 101166412497032) (lf 756690506821730332) (lf 101166412497032) (lf 101166412497032)) (node (lf 102158438002440724053245970) (lf 105014501376038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200477880) (lf 8117459182130410602508) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13624369291) (lf 981891933365026870) (lf 909835983628353606) (lf 13624369291)) (node (lf 1089973376418857106) (lf 92366493564968) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 909834883244310596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 8117414159328276348964) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946378259) (lf 837761893560287248) (lf 1946378259) (lf 1946378259)) (node (lf 136901614297257) (lf 9298113878533520130106) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852597349) (lf 9002749773083725561864) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 1098969576328986662) (lf 3309867) (lf 3309867))) (node (node (lf 12953329821) (lf 1116978477548142616) (lf 12953329821) (lf 12953329821)) (node (lf 96718788228421268019740704) (lf 945860934235734024) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852679251) (lf 909801898499457032) (lf 7852679251) (lf 7852679251)) (node (lf 3391835) (lf 108858631045168) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 138551552344080) (lf 945857084065988664) (lf 4630814725)) (node (lf 11476967565) (lf 7822257242551085383708) (lf 11476967565) (lf 11476967565)) (node (lf 8929206034056095482002) (lf 105015977410608) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 747687701318516772) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301723143) (lf 107215269527616) (lf 990907373990936658) (lf 5301723143)) (node (lf 7852204069) (lf 7822239238048180518958) (lf 7852204069) (lf 7852204069)) (node (lf 68725718605909) (lf 108864469827654) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 8117477209723059650596) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 95665028186128) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 9150548936441364922432) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047274535) (lf 765686710691774472) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 846770195413827626) (lf 3391803) (lf 3391803))) (node (node (lf 1026913085091496068) (lf 954858784151683096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728707) (lf 860288693293219852) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 738667311682322444) (lf 68727597867093) (lf 68727597867093)) (node (lf 3260777) (lf 134148204101680) (lf 3260777) (lf 3260777)))) (node (node (node (lf 10134560903) (lf 119859854393368) (lf 9002902924058358759484) (lf 10134560903)) (node (lf 131403384971431) (lf 954848890426392604) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852499029) (lf 860290894866645042) (lf 7852499029) (lf 7852499029)) (node (lf 141304224719069) (lf 801730896981262372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221203) (lf 1135024766928781398) (lf 221203) (lf 221203)) (node (lf 135802102669479) (lf 9150449847353957941294) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 120953527566399) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 846767993437683750) (lf 3408145) (lf 3408145))) (node (node (lf 846764701413228684) (lf 954868679756480528) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311931) (lf 1135043453861691470) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196226605860044840) (lf 7748434226463977652232) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293509) (lf 891810587452260400) (lf 3293509) (lf 3293509))) (node (node (lf 8486322021408760414342) (lf 102262098051096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13356277897) (lf 747687704472633380) (lf 13356277897) (lf 13356277897)) (node (lf 1135041812513980628) (lf 909804095509233676) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3539315) (lf 8117450195821876772914) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 9003001997752602951730) (lf 155659)) (node (lf 57728186064937) (lf 1135024762163740696) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315431437) (lf 90167202013220) (lf 7315431437) (lf 7315431437)) (node (lf 8121131113) (lf 7231970430594467725324) (lf 8121131113) (lf 8121131113))) (node (node (lf 92368171745412) (lf 819750800632234030) (lf 9002920942854914785348) (lf 92368171745412)) (node (lf 11216124835161333628944) (lf 8043618178033072422952) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1108003719927611542) (lf 1098983324787834936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105583) (lf 9002812838871671652388) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 756690501989793808) (lf 12282159251) (lf 12282159251)) (node (lf 4362543145) (lf 954863184077553718) (lf 4362543145) (lf 4362543145)) (node (lf 1876131) (lf 630578721601978376) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 7453367402570055188518) (lf 3178789) (lf 3178789))) (node (node (lf 1269903) (lf 138546787516432) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 74773166424072) (lf 516155) (lf 516155)) (node (lf 16040943791) (lf 846751503984590856) (lf 16040943791) (lf 16040943791)) (node (lf 3539279) (lf 103361072824368) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597587) (lf 105564055535632) (lf 9002893914660080746552) (lf 1597587)) (node (lf 10994736874783047434250) (lf 6862972507520915324956) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211795902611) (lf 1098969576328912934) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615675) (lf 8117477196528920117260) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944059559947) (lf 878307492936286266) (lf 990900776921169990) (lf 15944059559947)) (node (lf 466995) (lf 8043735271623384268840) (lf 466995) (lf 466995)) (node (lf 138003542139091) (lf 107764958167108) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050873) (lf 7305793448880598712356) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644171) (lf 963862685005709328) (lf 3959644171) (lf 3959644171)) (node (lf 136352328261814) (lf 9298276008120105762874) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315693637) (lf 6936723444023752441864) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 891806189405732906) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 837761893560287256) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 105012488110088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 111830139851395719213236274) (lf 990866691792273416) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3539291) (lf 111057654333488) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 100059182293016) (lf 9003002001051137835064) (lf 11074117765)) (node (lf 11409850508) (lf 9297996768450533867548) (lf 11409850508) (lf 11409850508)) (node (lf 696403) (lf 108864469516336) (lf 696403) (lf 696403)) (node (lf 68727329366077) (lf 7453232293481722200100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 95667109314694) (lf 10939662414) (lf 1098993765584830546) (lf 95667109314694)) (node (lf 958525) (lf 7084387489496965791790) (lf 958525) (lf 958525)) (node (lf 8389369941) (lf 111063493050442) (lf 8389369941) (lf 8389369941)) (node (lf 3457287) (lf 945846088681275428) (lf 3457287) (lf 3457287))) (node (node (lf 2214830093) (lf 954863182198259728) (lf 2214830093) (lf 2214830093)) (node (lf 102816351084699) (lf 9298140903429819285568) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 882780298319101960) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 882798992432857130) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 1116988373152940056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295801989) (lf 891789698409218060) (lf 14295801989) (lf 14295801989)) (node (lf 112434676557187077582389332) (lf 6789149493632830849036) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3195245) (lf 7453313365971596410930) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13355835527) (lf 878294296783290396) (lf 9002920938456868274236) (lf 13355835527)) (node (lf 1071961176664260774) (lf 9150566931048665137180) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 909832140035276850) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609606975708) (lf 891802890870849572) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013723795) (lf 136352529055856) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1135002771931119662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 7248609375) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 990883183661023270) (lf 3178773) (lf 3178773))) (node (node (lf 990895282853224588) (lf 1116998268757737488) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362575901) (lf 1117009263874408532) (lf 4362575901) (lf 4362575901)) (node (lf 7315742763) (lf 9002812823478508863496) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 97863783039024) (lf 3227975) (lf 3227975))) (node (node (lf 31338833174565) (lf 954868679756480536) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 860285396368900132) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 76973062094860) (lf 8121147447) (lf 8121147447)) (node (lf 3252619) (lf 7453376416366379712562) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 7231970454783723536440) (lf 1138821)) (node (lf 92919941079177) (lf 138546787516440) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920488879339946054) (lf 105014500917286) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121032761) (lf 7453367388276404027404) (lf 8121032761) (lf 8121032761))) (node (node (lf 5033517067) (lf 107214061289518) (lf 990899677141106756) (lf 5033517067)) (node (lf 63225878470707) (lf 7822284270745919422504) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120868889) (lf 891816086688284732) (lf 8120868889) (lf 8120868889)) (node (lf 2056383) (lf 7453313358275015016484) (lf 2056383) (lf 2056383))) (node (node (lf 14429905047) (lf 864776894657298448) (lf 14429905047) (lf 14429905047)) (node (lf 8120639529) (lf 9298276005921082507318) (lf 8120639529) (lf 8120639529)) (node (lf 1990891) (lf 6567779555349635563528) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 891803992664358950) (lf 3309861) (lf 3309861))) (node (node (lf 855771900466610318) (lf 819740897712504856) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1564859) (lf 860290892048072712) (lf 1564859) (lf 1564859)) (node (lf 62129722695729) (lf 8117450172732132589576) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293523) (lf 909834881834975280) (lf 3293523) (lf 3293523)))) (node (node (node (lf 73733) (lf 119859854393360) (lf 891813888537444408) (lf 73733)) (node (lf 15772016811) (lf 8043564128240474112028) (lf 15772016811) (lf 15772016811)) (node (lf 133605361377491) (lf 882810541734133802) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 8117513225325939146764) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887580933094851559428) (lf 1135014320964337722) (lf 945866979402203210) (lf 9887580933094851559428)) (node (lf 7852236851) (lf 8043744278822639026216) (lf 7852236851) (lf 7852236851)) (node (lf 138003542139035) (lf 1098986074036666436) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018049) (lf 882795693897973796) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550643867) (lf 1134999473395925008) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 1116998268757852224) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 8117315064743311228936) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 7231925411090868355114) (lf 3424565) (lf 3424565))) (node (node (lf 1368227) (lf 981877083783626776) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 1098983321566609416) (lf 1597507) (lf 1597507)) (node (lf 16443662515) (lf 1098953083654602760) (lf 16443662515) (lf 16443662515)) (node (lf 3162467) (lf 115455700910128) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1105927) (lf 107214866432024) (lf 7305793462074738245692) (lf 1105927)) (node (lf 1433647) (lf 864776897878818844) (lf 1433647) (lf 1433647)) (node (lf 7852433491) (lf 120959097602096) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672658419772) (lf 765702099828031524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 82208726765350394861289480) (lf 963886881576763476) (lf 134148204101736) (lf 82208726765350394861289480)) (node (lf 31339772796967) (lf 837765195719196718) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492372788973043740) (lf 1098989367538212938) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3260681) (lf 990882085223497764) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280076) (lf 1135007169977434128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 963886874261880910) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1108016365720617126) (lf 990866690986606600) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473729) (lf 9002920928561263624234) (lf 3473729) (lf 3473729))) (node (node (lf 100616656707719) (lf 963870381587218456) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027664488512300269574) (lf 990868890211549196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104933028069) (lf 747674511205515276) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375473) (lf 7231970451485188653106) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7305658333200028598407) (lf 864780749122306076) (lf 990895279094595644) (lf 7305658333200028598407)) (node (lf 35737416622121) (lf 6862972514117985091624) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 105015306715186) (lf 134155184283858) (lf 134155184283858)) (node (lf 1139548161054572732) (lf 90166933192740) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161436819) (lf 92361661284368) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 963865985285799982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 134148204101727) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 7231925408891845099558) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 7516831760) (lf 221207) (lf 221207)) (node (lf 12953559227) (lf 9298276023513268551766) (lf 12953559227) (lf 12953559227)) (node (lf 16846250187) (lf 7453313342881852227592) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 891813885987192880) (lf 3162443) (lf 3162443))) (node (node (lf 26940786663433) (lf 1116998268757737496) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491845314) (lf 882795693293994020) (lf 128657491845314) (lf 128657491845314)) (node (lf 16712130791) (lf 7305712370893166362636) (lf 16712130791) (lf 16712130791)) (node (lf 3449251) (lf 891810590002561074) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 13086425104) (lf 846777892263657528) (lf 1138823)) (node (lf 101166412513444) (lf 7084306414808068325404) (lf 101166412513444) (lf 101166412513444)) (node (lf 1728595) (lf 882810541465698342) (lf 1728595) (lf 1728595)) (node (lf 140754200477940) (lf 882782500026875916) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13624254603) (lf 95668451278894) (lf 1098986069003403332) (lf 13624254603)) (node (lf 133603213598867) (lf 9150449844055423057960) (lf 133603213598867) (lf 133603213598867)) (node (lf 189124053745688) (lf 1098981670956818492) (lf 189124053745688) (lf 189124053745688)) (node (lf 1153058960071049406) (lf 7231970443788607258660) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 204809) (lf 85769423388688) (lf 204809) (lf 204809)) (node (lf 66524816023577) (lf 9150449853951027707962) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 7453223270889304653832) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 945847188461338662) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 954848888546885656) (lf 4362346525) (lf 4362346525)) (node (lf 96716463925156082222497824) (lf 891817738707189768) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13577380161132323242032) (lf 8117459179931387346952) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3277145) (lf 1098986069003108400) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 136352529055760) (lf 909828286778523704) (lf 2483134469)) (node (lf 102816082649227) (lf 7822239228152575868956) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 105014769844266) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315739) (lf 990868891083964428) (lf 16846315739) (lf 16846315739))) (node (node (lf 1171471) (lf 981890282822516800) (lf 111057923014730) (lf 1171471)) (node (lf 4094107685) (lf 1116985074618597416) (lf 4094107685) (lf 4094107685)) (node (lf 1126020867820241050) (lf 945864779774967878) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195139) (lf 891802893152731172) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 95662746484752) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 954868681635692608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134155788124324) (lf 765686706665242632) (lf 134155788124324) (lf 134155788124324)) (node (lf 3473719) (lf 9002812842170206535722) (lf 3473719) (lf 3473719))) (node (node (lf 10773348921001831055364) (lf 819750793317302296) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 680003) (lf 860278797688422412) (lf 680003) (lf 680003)) (node (lf 16846315699) (lf 7231862344203410636812) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 120953527566384) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764803079) (lf 116561319460888) (lf 882808888037507132) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 981870486714171420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433477) (lf 12818677808) (lf 7852433477) (lf 7852433477)) (node (lf 114852675792886373586534460) (lf 7748398213060121411620) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10035244966473436872712) (lf 1135023667417153620) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 101717107957927) (lf 7822284274044454305838) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766869) (lf 1098993770618060882) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195149) (lf 1098968476817391652) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638221) (lf 102262098051088) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227823600260169882) (lf 1135023662652096590) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 6936777487219280986120) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 1098971775352274986) (lf 3178821) (lf 3178821))) (node (node (lf 127005875364007) (lf 864793387331960856) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 76973062479884) (lf 15503909063) (lf 15503909063)) (node (lf 9298276040563618513108) (lf 828739301008605196) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3482023) (lf 9002857882564526833714) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79790579942186610048679940) (lf 954870333855924252) (lf 1098981670956892220) (lf 79790579942186610048679940)) (node (lf 62126769446959) (lf 8043564134837543878696) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151175) (lf 882810542673657912) (lf 5839151175) (lf 5839151175)) (node (lf 1056879) (lf 6936777502612443775012) (lf 1056879) (lf 1056879))) (node (node (lf 5704491033) (lf 105557411430416) (lf 5704491033) (lf 5704491033)) (node (lf 3825655833) (lf 1116988373153480750) (lf 3825655833) (lf 3825655833)) (node (lf 942183) (lf 6567671468958578475016) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 828753597881057318) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 1117009263874179088) (lf 778263) (lf 778263)) (node (lf 16980091067) (lf 630578720997998600) (lf 16980091067) (lf 16980091067)) (node (lf 68727060930667) (lf 828737105475076104) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391821) (lf 101162049536048) (lf 3391821) (lf 3391821))) (node (node (lf 57727112241161) (lf 136347495546904) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738821) (lf 909817291058266148) (lf 6241738821) (lf 6241738821)) (node (lf 16577880247) (lf 7231952416195958210572) (lf 16577880247) (lf 16577880247)) (node (lf 3219847) (lf 909824988243640370) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 9002956961756329164850) (lf 90119)) (node (lf 57728185999397) (lf 1135023662652096536) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480589) (lf 105014367158308) (lf 7315480589) (lf 7315480589)) (node (lf 2039929) (lf 828739304229896204) (lf 2039929) (lf 2039929))) (node (node (lf 9740061028098951421956) (lf 1135014318951071772) (lf 8117477227315245695044) (lf 9740061028098951421956)) (node (lf 62126769446929) (lf 7084387486198430908456) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211594469526) (lf 105015709335608) (lf 118211594469526) (lf 118211594469526)) (node (lf 115457138689183988937637950) (lf 8117369123332002562084) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 7516389392) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 9150449851752004452406) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 7453115184498247565320) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 846767996659007526) (lf 3473695) (lf 3473695))) (node (node (lf 1319055) (lf 1117012562409111568) (lf 1319055) (lf 1319055)) (node (lf 1135012671898730652) (lf 860280996443275272) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7584211023) (lf 7748479262460251439112) (lf 7584211023) (lf 7584211023)) (node (lf 3440975) (lf 909830483788398640) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335435) (lf 95662008287248) (lf 8117450199120411656248) (lf 1335435)) (node (lf 1400875) (lf 9150341751067296202780) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 91266445205542) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140754200461496) (lf 891789699013197836) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 13624500363) (lf 107214598438966) (lf 8117513257211776352326) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 1116985074618318888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 945863680263340100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 846766896878944292) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 864783491727163408) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184553) (lf 981886980865081402) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047258181) (lf 6272640657369000624136) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 1098969576329019430) (lf 3326251) (lf 3326251))) (node (node (lf 1319069) (lf 1134992876326060056) (lf 1319069) (lf 1319069)) (node (lf 106115557171361) (lf 945830694914506760) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852679219) (lf 909801898767892488) (lf 7852679219) (lf 7852679219)) (node (lf 3440987) (lf 108858899480624) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 107212852920344) (lf 9002956965054864048184) (lf 9463472261)) (node (lf 12684976269) (lf 7896044218846057807900) (lf 12684976269) (lf 12684976269)) (node (lf 1744981) (lf 107756703440944) (lf 1744981) (lf 1744981)) (node (lf 9298289549712696230074) (lf 6789149506826970382372) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 1135012670153392192) (lf 9003002015344788996178) (lf 5301985295)) (node (lf 958521) (lf 819750797209681966) (lf 958521) (lf 958521)) (node (lf 8389369947) (lf 108858899685446) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 909817291662245924) (lf 3318163) (lf 3318163))) (node (node (lf 1946378253) (lf 1116988373152940048) (lf 1946378253) (lf 1946378253)) (node (lf 103916399583387) (lf 9298122889031309770816) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986798631) (lf 801715503818473480) (lf 7986798631) (lf 7986798631)) (node (lf 3440955) (lf 846770195682263082) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 963865983540641816) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 882810539720867852) (lf 1613893) (lf 1613893)) (node (lf 8389599349) (lf 738667311950757900) (lf 8389599349) (lf 8389599349)) (node (lf 3309929) (lf 6936804531906789441586) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208302727) (lf 13087146008) (lf 8117477222917199183932) (lf 11208302727)) (node (lf 131403384971407) (lf 9150539909450900865052) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433477) (lf 882810542271004722) (lf 7852433477) (lf 7852433477)) (node (lf 141304224719037) (lf 828752495148138532) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 417811) (lf 119857707090010) (lf 417811) (lf 417811)) (node (lf 135802102669463) (lf 9298023799943902789678) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135028616763703452) (lf 120953527591004) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3457297) (lf 882796790993518630) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489084556) (lf 963875879145439248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094124061) (lf 963886876006727764) (lf 4094124061) (lf 4094124061)) (node (lf 13282196226605860028456) (lf 8117369107938839773192) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342661) (lf 945853783786012720) (lf 3342661) (lf 3342661))) (node (node (lf 8486322024707295297670) (lf 1116994970222805016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630345) (lf 860280998322323492) (lf 1630345) (lf 1630345)) (node (lf 1135043461982748884) (lf 945832893065068556) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 3178869) (lf 882803390479368242) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 97863783481394) (lf 286739)) (node (lf 57727649128457) (lf 1117012562409111576) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315628045) (lf 1098983323445657636) (lf 7315628045) (lf 7315628045)) (node (lf 66528306077753) (lf 7453331359479384997900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1138699) (lf 878301994572759086) (lf 8117513256112264724548) (lf 1138699)) (node (lf 1466419) (lf 837761897184313384) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 882810542942093372) (lf 8120885333) (lf 8120885333)) (node (lf 2105535) (lf 6936804524210208047140) (lf 2105535) (lf 2105535))) (node (node (lf 14429642899) (lf 783712100156669968) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 9150539923744552026166) (lf 4362543129) (lf 4362543129)) (node (lf 1925351) (lf 630578721870413832) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 882796793409601574) (lf 3195173) (lf 3195173))) (node (node (lf 1564827) (lf 1135043453861691408) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 860285394489851912) (lf 516151) (lf 516151)) (node (lf 16040911023) (lf 9002857859474782650376) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 103361341259824) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7158066364012550996100) (lf 107215269134352) (lf 7453376419664914595896) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 7084333436405832597532) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361361107) (lf 860285396771553322) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332411) (lf 909804097522712588) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946263563) (lf 954870335869190202) (lf 108858899759174) (lf 1946263563)) (node (lf 7852204083) (lf 954855487496159272) (lf 7852204083) (lf 7852204083)) (node (lf 121510733439131) (lf 107759119622212) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 7453367401470543560740) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 981877083783626768) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475176) (lf 954868679756595264) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693605) (lf 7231871349203642138632) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 93465468076074) (lf 3244337) (lf 3244337))) (node (node (lf 352291) (lf 864783491727163416) (lf 352291) (lf 352291)) (node (lf 9445602264933595545760) (lf 74773770788872) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577896691) (lf 990866692060708872) (lf 16577896691) (lf 16577896691)) (node (lf 3178845) (lf 111057922768944) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221601413) (lf 100060054863896) (lf 101162318364728) (lf 13221601413)) (node (lf 12617859212) (lf 864776895597117468) (lf 12617859212) (lf 12617859212)) (node (lf 6241820755) (lf 108858027065392) (lf 6241820755) (lf 6241820755)) (node (lf 68727329235005) (lf 8117315080136474017828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 26939175854089) (lf 13087146062) (lf 120953527664732) (lf 26939175854089)) (node (lf 958501) (lf 837765193437495342) (lf 958501) (lf 958501)) (node (lf 6241820701) (lf 111057654505546) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 945846088949710884) (lf 3178761) (lf 3178761))) (node (node (lf 4093878285) (lf 981884780365135888) (lf 4093878285) (lf 4093878285)) (node (lf 138001260109995) (lf 1116998268758130752) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781959) (lf 891787497708060680) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 882798992701292586) (lf 3375425) (lf 3375425))) (node (node (lf 100617059377319) (lf 1135002771930857496) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 909804095509356556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104933028083) (lf 7305658327697637818380) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244397) (lf 8117396152626348228658) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 945859282820808764) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1116978477548830748) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206597) (lf 945860937054306354) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153060609606975676) (lf 909817289648767012) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161207443) (lf 138549404860528) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 954858786031042606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2105565) (lf 134153237332072) (lf 2105565) (lf 2105565)) (node (lf 3195157) (lf 91266444820518) (lf 3195157) (lf 3195157))) (node (node (lf 270363) (lf 1135012667535654928) (lf 270363) (lf 270363)) (node (lf 8389140541) (lf 1135023662652325972) (lf 8389140541) (lf 8389140541)) (node (lf 7181262891) (lf 6936804508817045258248) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 1098976173398310960) (lf 3260743) (lf 3260743))) (node (node (lf 22542605918217) (lf 963875879145439256) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107553867) (lf 860288694903832612) (lf 6107553867) (lf 6107553867)) (node (lf 7986896951) (lf 1098955282677366796) (lf 7986896951) (lf 7986896951)) (node (lf 3375481) (lf 7748524321546269409330) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 7453331383668640809016) (lf 1204357)) (node (lf 101716168335497) (lf 1135043453861691416) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322848423038629232654) (lf 860285396503117862) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 113643749955258445950943288) (lf 7748515293456293724172) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9597722763) (lf 963865988708352046) (lf 990899677409542212) (lf 9597722763)) (node (lf 102816619585683) (lf 7896071247040891846696) (lf 102816619585683) (lf 102816619585683)) (node (lf 189124053745748) (lf 105015977771068) (lf 189124053745748) (lf 189124053745748)) (node (lf 2023663) (lf 828752498369429540) (lf 2023663) (lf 2023663))) (node (node (lf 963870385950048390) (lf 85767141687312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639513) (lf 7822284280641524072506) (lf 8120639513) (lf 8120639513)) (node (lf 1925315) (lf 6789140484234552836104) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 891803992932794406) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 837755296490422296) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 846751503112175624) (lf 1564855) (lf 1564855)) (node (lf 70926084153393) (lf 882780300735184904) (lf 70926084153393) (lf 70926084153393)) (node (lf 3342675) (lf 990899676335603760) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483101701) (lf 10939662352) (lf 9002902921859335503928) (lf 2483101701)) (node (lf 12550758539) (lf 783712104586002460) (lf 12550758539) (lf 12550758539)) (node (lf 120410953375891) (lf 882798991828877354) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 945832894541742092) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537246859) (lf 107215269249088) (lf 945866979670638666) (lf 10537246859)) (node (lf 417829) (lf 963862686750916648) (lf 417829) (lf 417829)) (node (lf 138003407855771) (lf 1098986069003329604) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105537) (lf 882795694166409252) (lf 2105537) (lf 2105537))) (node (node (lf 14698127515) (lf 819750793317302288) (lf 14698127515) (lf 14698127515)) (node (lf 33539064487979) (lf 1135012667535769664) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547845) (lf 747672311913824264) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 7305712387385840779306) (lf 3359031) (lf 3359031))) (node (node (lf 1400995) (lf 92366493253656) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1098953083654496264) (lf 565315) (lf 565315)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275)) (node (lf 3195235) (lf 115455969345584) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1006706695) (lf 105557411520536) (lf 7453367414664683094076) (lf 1006706695)) (node (lf 26941189349415) (lf 9150449837458353291292) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241820741) (lf 12818645040) (lf 6241820741) (lf 6241820741)) (node (lf 114852675792889672658288700) (lf 6567806592340562624548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10035172900632860393480) (lf 981901280086278228) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855654) (lf 9150422825756193669166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853205) (lf 115461539561554) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 9003001990056021557284) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 864793387331960848) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 981901273039798350) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66527500754985) (lf 74773770403848) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 945849387484594218) (lf 3506497) (lf 3506497))) (node (node (lf 127005875314855) (lf 100063074762776) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736546106338197510) (lf 105012756545548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104933028053) (lf 7305676342096147333132) (lf 139104933028053) (lf 139104933028053)) (node (lf 3408241) (lf 7305757427780161077298) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 878307490923020316) (lf 990895279363031100) (lf 1122313)) (node (lf 26941189333009) (lf 7084333443002902364200) (lf 26941189333009) (lf 26941189333009)) (node (lf 134154714497220) (lf 1098983324385181746) (lf 134154714497220) (lf 134154714497220)) (node (lf 1153060609204125884) (lf 90167201628196) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 945853788618670227) (lf 95660598820880) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515577) (lf 981880383795314734) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 6051162634893771505672) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 7305712385186817523750) (lf 3375389) (lf 3375389))) (node (node (lf 221199) (lf 138546787237904) (lf 221199) (lf 221199)) (node (lf 106115557187741) (lf 1117012562409291866) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846250155) (lf 7748461248061741924360) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 909828284765110320) (lf 3244363) (lf 3244363))) (node (node (lf 57727649128487) (lf 1135012667535654936) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860392116362) (lf 891817740586237988) (lf 119860392116362) (lf 119860392116362)) (node (lf 16712130775) (lf 801717706465624076) (lf 16712130775) (lf 16712130775)) (node (lf 3473785) (lf 9002902918560800620594) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204359) (lf 89620666875920) (lf 9002857885863061717048) (lf 1204359)) (node (lf 92919873962120) (lf 756690504540028956) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033618231379) (lf 882796792805621798) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315284664) (lf 9002893890470824935436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11476787339) (lf 1116988376039227438) (lf 1098986069003436100) (lf 11476787339)) (node (lf 837769598262853778) (lf 9298023796645367906344) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 189124053729304) (lf 891820491177246788) (lf 189124053729304) (lf 189124053729304)) (node (lf 2105473) (lf 7305757420083579682852) (lf 2105473) (lf 2105473))) (node (node (lf 466969) (lf 1116978477548142608) (lf 466969) (lf 466969)) (node (lf 66524279021593) (lf 9298023806540972556346) (lf 66524279021593) (lf 66524279021593)) (node (lf 8929278100447367282850) (lf 8117306057544056471560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 990883184466690086) (lf 3326247) (lf 3326247))) (node (node (lf 2214797329) (lf 963856087935844376) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268288241712) (lf 891787499385962504) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13577380161132323209264) (lf 891787499989942280) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3293529) (lf 909835981346619440) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630618117) (lf 138546786885648) (lf 909828287046959160) (lf 4630618117)) (node (lf 129204361715851) (lf 819740901605031964) (lf 129204361715851) (lf 129204361715851)) (node (lf 8043744303020015894674) (lf 1098983323848310826) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315707) (lf 76973062553612) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 981891934036115520) (lf 1098989367538286666) (lf 3154255887)) (node (lf 499769) (lf 1134999473396514856) (lf 499769) (lf 499769)) (node (lf 1126020867820175514) (lf 990900776048754758) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3219847) (lf 891802893421166628) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 954858784151683088) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 9150539929242110165056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 6567806576947399835656) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 7231952432688632627242) (lf 3506487) (lf 3506487))) (node (node (lf 11342749829) (lf 837765192095219736) (lf 11342749829) (lf 11342749829)) (node (lf 1614019) (lf 860280996711710732) (lf 1614019) (lf 1614019)) (node (lf 16309182643) (lf 7305649320498383061004) (lf 16309182643) (lf 16309182643)) (node (lf 3178857) (lf 1098999263142838320) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4765048839) (lf 117653515821080) (lf 882808888305942588) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 85769423798300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 696389) (lf 134153237332016) (lf 696389) (lf 696389)) (node (lf 139105067245789) (lf 8117333094534983532580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10035244966473436856328) (lf 981902379597906006) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 101717107957911) (lf 7896071250339426730030) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733455517) (lf 1098993765584724050) (lf 121510733455517) (lf 121510733455517)) (node (lf 3244301) (lf 7231889380094826070054) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 1116994970222805008) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 119854284357710) (lf 1548349) (lf 1548349)) (node (lf 108807751488355205487820840) (lf 7231925392399170682888) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195205) (lf 828760191729549360) (lf 3195205) (lf 3195205))) (node (node (lf 6715398561535624495238) (lf 954865381221548056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 1098983321835044876) (lf 14430036103) (lf 14430036103)) (node (lf 1135043461982863588) (lf 846753699786522636) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3506545) (lf 7305793456577180106802) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9739988966106397196292) (lf 963877533110681628) (lf 1098981670956924988) (lf 9739988966106397196292)) (node (lf 62125695688721) (lf 783718701655769128) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164807) (lf 882806688410271800) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 7231925407792333471780) (lf 1007735) (lf 1007735))) (node (node (lf 696345) (lf 5234688016) (lf 696345) (lf 696345)) (node (lf 8120639543) (lf 1135002771931398190) (lf 8120639543) (lf 8120639543)) (node (lf 843811) (lf 6789032397843495747592) (lf 843811) (lf 843811)) (node (lf 3522845) (lf 828753598149492774) (lf 3522845) (lf 3522845))) (node (node (lf 516111) (lf 1135023662652096528) (lf 516111) (lf 516111)) (node (lf 12953559197) (lf 860277697908342792) (lf 12953559197) (lf 12953559197)) (node (lf 68727060930661) (lf 9002839845076273135624) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457357) (lf 101162317971504) (lf 3457357) (lf 3457357))) (node (node (lf 31339370061861) (lf 138546787237912) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315480645) (lf 945860936114782244) (lf 7315480645) (lf 7315480645)) (node (lf 16577781975) (lf 7305739392490930634764) (lf 16577781975) (lf 16577781975)) (node (lf 3375485) (lf 909824988512075826) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 990889781536456754) (lf 155655)) (node (lf 57727112224777) (lf 117655261069336) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628101) (lf 90166933577764) (lf 7315628101) (lf 7315628101)) (node (lf 66528440393833) (lf 828739304498331660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11342520455) (lf 783718705078321192) (lf 909834883848290372) (lf 11342520455)) (node (lf 11216124835161333678120) (lf 837761894902612008) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135254360342678) (lf 101162049855544) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105595) (lf 801730900605157412) (lf 2105595) (lf 2105595))) (node (node (lf 5838675991) (lf 136347495104528) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136297) (lf 9298023804341949300790) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 7748263089678137262088) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 9002857875967457067046) (lf 3490079) (lf 3490079))) (node (node (lf 1564833) (lf 1135026961187029008) (lf 1564833) (lf 1564833)) (node (lf 1564735) (lf 765686709819359240) (lf 1564735) (lf 1564735)) (node (lf 7584210991) (lf 8117414143935113560072) (lf 7584210991) (lf 7584210991)) (node (lf 3457359) (lf 945859281344233520) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 107214061027344) (lf 882806689014251576) (lf 1597579)) (node (lf 32438747488267) (lf 9297915703657241051164) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953392339) (lf 105014501408806) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 891789699281633292) (lf 2056315) (lf 2056315))) (node (node (lf 7453250302387237781643) (lf 1116999922186387510) (lf 945864780378947654) (lf 7453250302387237781643)) (node (lf 4094107699) (lf 1134999473396236328) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825607806998102042) (lf 990899676537126980) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658034753) (lf 846766897147379748) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 92364211552272) (lf 6107144219) (lf 6107144219)) (node (lf 105565532897448) (lf 9150566947541339553850) (lf 105565532897448) (lf 105565532897448)) (node (lf 7047258149) (lf 747672308155727880) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 801734195516145706) (lf 3359023) (lf 3359023))) (node (node (lf 1581217) (lf 783718697226534936) (lf 1581217) (lf 1581217)) (node (lf 141300197728441) (lf 990896930509520904) (lf 141300197728441) (lf 141300197728441)) (node (lf 8255332403) (lf 8117513223126915891208) (lf 8255332403) (lf 8255332403)) (node (lf 3473755) (lf 1098987168514752560) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 95660598911000) (lf 990893080071340088) (lf 11074084997)) (node (lf 12684927117) (lf 837755300114546716) (lf 12684927117) (lf 12684927117)) (node (lf 5704933445) (lf 107764957872176) (lf 5704933445) (lf 5704933445)) (node (lf 2072701) (lf 6936723459416915230756) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 1135014321366990912) (lf 115455969525842) (lf 11745222795)) (node (lf 499749) (lf 9150404811357684154414) (lf 499749) (lf 499749)) (node (lf 6241869853) (lf 1098987173548294214) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 909817291930681380) (lf 3326211) (lf 3326211))) (node (node (lf 4093878299) (lf 1135002771930857488) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393259) (lf 981890279399964736) (lf 138001394393259) (lf 138001394393259)) (node (lf 6912794663) (lf 828737101985349640) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 7305793452179133595690) (lf 3506491) (lf 3506491))) (node (node (lf 88858040197222780681601030) (lf 981880382318559256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940565910645915652) (lf 882782499154460684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121131093) (lf 9002749775282748817420) (lf 8121131093) (lf 8121131093)) (node (lf 3342697) (lf 7231952437086679138354) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355786375) (lf 136352529055768) (lf 909830485801779260) (lf 13355786375)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 891817741525762098) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224522429) (lf 846766893926055972) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 679955) (lf 119859854573658) (lf 679955) (lf 679955)) (node (lf 100617327796375) (lf 954858784151945262) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 1098999263142862940) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 891803990382477350) (lf 3490065) (lf 3490065))) (node (node (lf 990895282853224602) (lf 981890277923356688) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107771) (lf 9298122900026426048596) (lf 8389107771) (lf 8389107771)) (node (lf 1925227) (lf 801715507442368520) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 990889780730806320) (lf 3162439) (lf 3162439))) (node (node (lf 1384489) (lf 1135009369000722456) (lf 1384489) (lf 1384489)) (node (lf 1613961) (lf 90164181729316) (lf 1613961) (lf 1613961)) (node (lf 2023543) (lf 990868890009862156) (lf 2023543) (lf 2023543)) (node (lf 3195253) (lf 882803390747803698) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 1098976173398753330) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1135026961187029016) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495254456089526284) (lf 1098968476817285156) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8121131065) (lf 846753702739410956) (lf 8121131065) (lf 8121131065))) (node (node (lf 2885787659) (lf 837765199141748782) (lf 945863681135755332) (lf 2885787659)) (node (lf 3959873587) (lf 9150422822457658785832) (lf 3959873587) (lf 3959873587)) (node (lf 5839167513) (lf 882808887433527356) (lf 5839167513) (lf 5839167513)) (node (lf 2056439) (lf 7231952429390097743908) (lf 2056439) (lf 2056439))) (node (node (lf 12282159239) (lf 819740897712504848) (lf 12282159239) (lf 12282159239)) (node (lf 8120705081) (lf 1116992771199991862) (lf 8120705081) (lf 8120705081)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 882796793678037030) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 756690501989793816) (lf 1237135) (lf 1237135)) (node (lf 516143) (lf 860288693024784392) (lf 516143) (lf 516143)) (node (lf 131407344877742) (lf 7453367386077380771848) (lf 131407344877742) (lf 131407344877742)) (node (lf 3195219) (lf 1098981670956531760) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1089541) (lf 13086867472) (lf 8117459206319666413624) (lf 1089541)) (node (lf 12550791339) (lf 783712102304301084) (lf 12550791339) (lf 12550791339)) (node (lf 120410819158163) (lf 860288695306485802) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255266907) (lf 909804097791148044) (lf 8255266907) (lf 8255266907))) (node (node (lf 15944059559941) (lf 102265521045562) (lf 1098987168515031110) (lf 15944059559941)) (node (lf 4094058533) (lf 9150539916047970631720) (lf 4094058533) (lf 4094058533)) (node (lf 138003542139083) (lf 107764958199876) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050817) (lf 7748515306650433257508) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361555) (lf 92366493253648) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120780456) (lf 981890277923471424) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852564549) (lf 7453232278088559411208) (lf 7852564549) (lf 7852564549)) (node (lf 3326257) (lf 93465736511530) (lf 3326257) (lf 3326257))) (node (node (lf 417827) (lf 92364211552280) (lf 417827) (lf 417827)) (node (lf 1153027620231151776) (lf 105012488142856) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846332147) (lf 74774039298056) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 1098989367538040880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 107214597963800) (lf 1098979471933636664) (lf 13221798021)) (node (lf 103365502861452) (lf 7822284264148849655836) (lf 103365502861452) (lf 103365502861452)) (node (lf 64327135158341) (lf 111063492804656) (lf 64327135158341) (lf 64327135158341)) (node (lf 68726792364093) (lf 747687705076613156) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 26939175837705) (lf 138549404860494) (lf 1098999263142936668) (lf 26939175837705)) (node (lf 11363716799950966112292) (lf 7822257252446690033710) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725718556701) (lf 111063493083210) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 9002956954059747770404) (lf 3211529) (lf 3211529))) (node (node (lf 6241361933) (lf 100063074762768) (lf 6241361933) (lf 6241361933)) (node (lf 138001260109979) (lf 1135012667536048192) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781927) (lf 909801896485978120) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 891806191687614506) (lf 3408193) (lf 3408193))) (node (node (lf 96218610196615) (lf 864791188308672536) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 909832137485139980) (lf 1630279) (lf 1630279)) (node (lf 136905641320661) (lf 7748380185467472363532) (lf 136905641320661) (lf 136905641320661)) (node (lf 3260781) (lf 828760195219259442) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13355901063) (lf 878301993364799516) (lf 945859283089244220) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1134992876326748188) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 990896933328093234) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513900345000124) (lf 945846087204601892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013756563) (lf 1135043458626453624) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9150539919346505515054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810593) (lf 134148204068959) (lf 1810593) (lf 1810593)) (node (lf 3277077) (lf 91266713255974) (lf 3277077) (lf 3277077))) (node (node (lf 270359) (lf 116553870327824) (lf 270359) (lf 270359)) (node (lf 68723839311901) (lf 9298276022413756923988) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 846777889042399280) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241189) (lf 981890277923356696) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 860290893927120932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 6789203536828359393292) (lf 7986667575) (lf 7986667575)) (node (lf 3408249) (lf 8117459203021131530290) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 8117414170323392626744) (lf 1335429)) (node (lf 101716168319113) (lf 6420223628153316507676) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920488879339945998) (lf 860288695038050342) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905775554745) (lf 8117450174931155845132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403029131) (lf 981880387217866798) (lf 9003002007648207601732) (lf 10403029131)) (node (lf 133603213631667) (lf 8043645199630836695080) (lf 133603213631667) (lf 133603213631667)) (node (lf 189121772027928) (lf 103361073111100) (lf 189121772027928) (lf 189121772027928)) (node (lf 2023615) (lf 828752498637864996) (lf 2023615) (lf 2023615))) (node (node (lf 204823) (lf 954848888546885648) (lf 204823) (lf 204823)) (node (lf 35737953443865) (lf 8043645209526441345082) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925283) (lf 6936714436824497684488) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 909818391173873702) (lf 3162407) (lf 3162407))) (node (node (lf 2214830105) (lf 864776894657298456) (lf 2214830105) (lf 2214830105)) (node (lf 1564847) (lf 882810539452432392) (lf 1564847) (lf 1564847)) (node (lf 13577380161132323242088) (lf 882780301003620360) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178841) (lf 107759119401008) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 7516741648) (lf 7748542339243313807416) (lf 4630585349)) (node (lf 15772115115) (lf 9150368772665060474908) (lf 15772115115) (lf 15772115115)) (node (lf 133605092909203) (lf 891817740988891178) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599003) (lf 945832894810177548) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537246853) (lf 954870336271843392) (lf 990902975675990090) (lf 10537246853)) (node (lf 7852154917) (lf 981877085260431400) (lf 7852154917) (lf 7852154917)) (node (lf 1126020867820241098) (lf 909835982755938374) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162371) (lf 9002893903664964468772) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 837765192095219728) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 7896161332227578953792) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547813) (lf 747672312182259720) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 7453286339975785627690) (lf 3408183) (lf 3408183))) (node (node (lf 1466531) (lf 1116985074618007576) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 860277698176778252) (lf 581699) (lf 581699)) (node (lf 16577880243) (lf 738667307924226060) (lf 16577880243) (lf 16577880243)) (node (lf 3260771) (lf 1098993765584617520) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1543577607) (lf 107215269134360) (lf 7748515319844572790844) (lf 1543577607)) (node (lf 26941189316623) (lf 9298023790048298139676) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852499029) (lf 6980100144) (lf 7852499029) (lf 7852499029)) (node (lf 114852675792889672121417788) (lf 7305676355290286866468) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035244958226898321416) (lf 116561319690324) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407855638) (lf 9297996778346138517550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 115455701016658) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 90167202086948) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 954865381221548048) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 116555749425230) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642341) (lf 74774038839304) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 990885383758381098) (lf 3522881) (lf 3522881))) (node (node (lf 127004935774343) (lf 1116992771199516696) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504384708614) (lf 76972794044428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905641205973) (lf 765688909715030028) (lf 136905641205973) (lf 136905641205973)) (node (lf 3441009) (lf 846774593460338738) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13745036271623) (lf 89620667285532) (lf 9003002003250161090620) (lf 13745036271623)) (node (lf 62125695688745) (lf 783718699374067752) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184283844) (lf 860290895269298232) (lf 134155184283844) (lf 134155184283844)) (node (lf 1056891) (lf 1098968476816900132) (lf 1056891) (lf 1056891))) (node (node (lf 237587) (lf 100059182202896) (lf 237587) (lf 237587)) (node (lf 4362543159) (lf 9150566940944269787182) (lf 4362543159) (lf 4362543159)) (node (lf 942181) (lf 6124949611188743929864) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 9002812839971183280166) (lf 3391773) (lf 3391773))) (node (node (lf 778267) (lf 963886874261880848) (lf 778267) (lf 778267)) (node (lf 139101174472891) (lf 1135043453861691504) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772246187) (lf 8117396129536604045320) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 945857082320945200) (lf 3260747) (lf 3260747))) (node (node (lf 31338833174537) (lf 116553870327832) (lf 31338833174537) (lf 31338833174537)) (node (lf 128656485138570) (lf 891802892548751396) (lf 128656485138570) (lf 128656485138570)) (node (lf 16712130743) (lf 9002812825677532119052) (lf 16712130743) (lf 16712130743)) (node (lf 3539321) (lf 7748542335944778924082) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335431) (lf 85766403489808) (lf 7305793459875714990136) (lf 1335431)) (node (lf 828755251310133384) (lf 7822176177757792567324) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438020456222141603906) (lf 891817740720455718) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153058410315284664) (lf 7453376395475658784780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624270987) (lf 1135002774548742190) (lf 8117477228414757322822) (lf 13624270987)) (node (lf 1089973376620322978) (lf 954855485617061928) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 891820484734795844) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 7453331372673524531236) (lf 8658067577) (lf 8658067577))) (node (node (lf 3825410057) (lf 1134992876326060048) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719529) (lf 954865383100809274) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876069) (lf 738665112659066888) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 990883184735125542) (lf 3162411) (lf 3162411))) (node (node (lf 4362346521) (lf 981870486713761816) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 909832137216704520) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577380161132188991536) (lf 891787500258377736) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3342681) (lf 945864778902454320) (lf 3342681) (lf 3342681)))) (node (node (node (lf 303109) (lf 138549404860432) (lf 9002920936257845018680) (lf 303109)) (node (lf 8633913991695749628042) (lf 9150404801462079504412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 105015306240048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846250203) (lf 1098955282677825548) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 105564055928896) (lf 1098989367538319434) (lf 5301739535)) (node (lf 7852236857) (lf 9298275998224501112872) (lf 7852236857) (lf 7852236857)) (node (lf 1126020317460381850) (lf 108864469794886) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3252619) (lf 9002902910864219226148) (lf 3252619) (lf 3252619))) (node (node (lf 14698373275) (lf 963865983540641808) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 9298113881832055013440) (lf 103916399648939) (lf 103916399648939)) (node (lf 7449944167) (lf 6789167505832317108232) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 7453313361573549899818) (lf 3522871) (lf 3522871))) (node (node (lf 15369314469) (lf 864786790262095896) (lf 15369314469) (lf 15369314469)) (node (lf 1630403) (lf 105012756086796) (lf 1630403) (lf 1630403)) (node (lf 9224480056519836713138) (lf 7453223273088327909388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211625) (lf 7248609328) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79187223900077411688054791) (lf 117658683621400) (lf 9002893916859104002108) (lf 79187223900077411688054791)) (node (lf 91277957943849737030778894) (lf 1134992876326469660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 958549) (lf 134148203995184) (lf 958549) (lf 958549)) (node (lf 139105067245757) (lf 765702103854563364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1204243) (lf 117660831318102) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 8043645202929371578414) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353237) (lf 120959097700444) (lf 16980353237) (lf 16980353237)) (node (lf 3260685) (lf 765703203366191142) (lf 3260685) (lf 3260685))) (node (node (lf 121508719763613) (lf 1135009369000722448) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362575931) (lf 1135026961187029070) (lf 4362575931) (lf 4362575931)) (node (lf 13282160193960349040680) (lf 7305712368694143107080) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 846774590507466800) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707362447522) (lf 963872580610506776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 1098955282677751820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135043461982863572) (lf 882782497342357516) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3539313) (lf 7453367409167124955186) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740061023700435124228) (lf 981891931620196380) (lf 7453376426261984362564) (lf 9740061023700435124228)) (node (lf 35737416572945) (lf 9297942731852075089960) (lf 35737416572945) (lf 35737416572945)) (node (lf 118211661586583) (lf 891817741928415288) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 7305712384087305895972) (lf 1007727) (lf 1007727))) (node (node (lf 696349) (lf 116553869885456) (lf 696349) (lf 696349)) (node (lf 35737953558569) (lf 9298276001523035996206) (lf 35737953558569) (lf 35737953558569)) (node (lf 942115) (lf 6936606350433440595976) (lf 942115) (lf 942115)) (node (lf 3359007) (lf 7231970444888118886438) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 117655261069328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16980123837) (lf 738665112055087112) (lf 16980123837) (lf 16980123837)) (node (lf 8389533805) (lf 7231970428395444469768) (lf 8389533805) (lf 8389533805)) (node (lf 3490125) (lf 1098979471933243440) (lf 3490125) (lf 3490125))) (node (node (lf 26940786647049) (lf 963886874261880856) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730061) (lf 945846088077295652) (lf 5033730061) (lf 5033730061)) (node (lf 16577781943) (lf 7453313345080875483148) (lf 16577781943) (lf 16577781943)) (node (lf 3391869) (lf 9002920932959310135346) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p32306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467286ac3bd21a9469e1de91a6a35f06d48d751958726465289dc551227545962b69164a26f0f0489b5139878244e289fc5bd227d44861e09120a237069488d511d87164472896c3c12259444e1db91128d7f0e4c35f426b872e09aa138c39704e10f361de83cc87eb0f041fa43f387820fca176c39505d90bc61ca82f085e70e54179443b878610ea1adc39306b50d561c9835486a70e4c1a941e38366078a0efc1b303bd07960d981e4853b06dc14e42a1836e0a82221c3c3088510f61e1843c83bb06cc0ee42eb872a0baa177c39505dd179606385e4854b06dc152429f836e0a7a151c1b7054508fe0da823e87bf0efc1ef43f787820fda1fcc3c107f111061e1844087570e441d543a987220ea28e2c3bf2389458e0d89162a2a3068c8a85115836e4452884c3952211476687483e8819309a4064808a8e031c040bf51178722445a8ebc041078d475628785dc8e731fcc39c51d3a026406c2058df8a3a308bc1a941c383ba077c00885030385473e8ab8330a39b01a48e181e0a39704f43e551c980ca01c41f451c78d36099c0c951c580e215441ef51c38192031c01643c7876a0f1a8e0c4df09e146fe7c4814d1bcd0c161e183048fe3114c84646fd8eb21bf2251c12d0c62107425143078fe61fc2181c307237e26b418189a8a37f0c6c1848a80860f0c741838319139d38c61fe840b1c6146f62259090a377425c22890c4887f1a24347866a860b16f421f42ff860a0bfa8dcc3c3077a11d28dbc131016a058a8dac5fd07b61222838d07108a2417a8d9cf9b08a23eda21fc0f3087d2226444886700f220ea8d8c0b1120d46be1e085770a390d5e1c98356a35b011c8d5c065011546a62b5808f0a0208ac3dd87258e961c92182c305062e0c04541430595360c1458251a7809e0f3217fc9d7136e0bfc4f951a58032008404551a3a33646728d0c01d0115467e3458670a33b01940f1519b8a9e152c34d5199845e0d528cbc27d15c52c865328b2106c22cf28cac63906ad0eb635783aca3270f0c21f51918a82016c2b0918f810246363e286d58f5e1b528c5c0bd04b90d661c98358a3130e4c31c8358a30f1a7c2e2865484df0e5c13751858722068c1d451838a4a15828c0c1ad011e08a28bfc26b22fb16342c5851ca2f711ec24c5177835a023c1164e2b87be0fa21d8c6b50761385e71591771c2e0ff471d51779c5645dc1fd8e1aa2f314941e35177880238ae7178e2b080e384a8bac11b1a8d45ce34786870c4545c610681f31ba145be69b8d5703ea36ba8b6c6a10ca945ae77281fb1f2d45a61c985af0b660d6a8b3c40307fe42528b2c1ad012608b23b1c7af0ec5458e29c804f0385458629b85dc8de31ebc378515f8eca1bce3a586f2a2bb14342878644a1d31544874515b87221ad40d383aca2b31abc33851578d6a069c1d751558d4218a42bf84c50cae166c8a9c7ff10021f528a8c381229f1abc1d7514d8d460e7a8a5c71f0e15452689886ab0d35451e138809f07ed4516049822aa28709dc1408938a2834504298852d2139450675a85291d6d44fe079844285af0e3416b513d877e01ac1ef513b85b643a289cc09b07e944de09a813107e944d6088802d025e064a393c80d0e4d1bde40086f6a26716743b9c7730f0144c631a86330a3944be2b7858e83c306cc0f0512d81360fda874c1b321d144ae1c886b306420ec2894c57307ee0fcc012863b0a39449e1c883b0a24b05d406c5123824e1292890c09b07f1447e31d842d09754476318812d0675446e27084f0a2330e4c321869aa22f069c1d851158b7a03cc150416b8b5a14742f985e082d305a40c0816aa227151c02e83d6a22306ec367c07f0e1a18963fd86ce8c4318943448620a21f081c0dd510d8d721d6a885c20103751f363f587cca213180408982eea207180408984868ddf1f4437747d3830a060c137869505e11f2e31b84ba8f830f042bb80a507ed1afe32083548d7b164c290864b05121cac39686bd0d7e1f2c3e085810e3b13e42af47178ac219d6881871684db0e5c13646738ce61a1c33a46c98d921c723b7c7af0edd1dce40687d28ecf1fe43b946b98d721d9a883c1b1038544163b391038ff21ef23bec7db0ef944062b585691cb11c7e3fc871ea1ff10047ca47918ad615a47a446c18d821e4287ec54107a91efe35e87bea1f70f8471247698d7a1da2795c3e11e5543e61f08de0a1ef182c6f647798d42167238cc7fb0e3109a61cb82688d8b1b143bc50f58e321fec39050efa1de370a879c7f90e2d43c62a18560a1df14e470c46e58fb61b92088c10d022200b2087c10f021600b21d7c391075d43b609a84baa1d702f413c80daa1d301c40f150e78e8220343fe43a187120e822f2c68d0d1608c413645df8bca141c2ef50e5a1ca439c18a82fd139d439e8728b0505f627ca872c30f05ee0c344eb42c3858640f42059020858710141ff9028857f102c82a42bb8366008428881e485670b6c19541bb835206ea157c1b30a1e0a5c0f242a7854e0acc1618ea905523f6a153c2af057e0a9c15d8e8aa1bf1a34343813306ad0b0e15682c31cf50ace86f82af855e0acc1648e78855f3a641578fd0a1c709ec870c285126d437e7468fc5056e407286ec06900da064a86dc27b050a251286cc21104a1435e343813f0975435602683cc99eb00cc01c803f19e9) (ReplayFast.packedGroup 6 0x914911529b825a484c59952998d6a13c2949c3b1151e2d328d4c6b522352a3e1be915687630ec4535ca5501f227ca1d8c3b1123a03e448343b1a52a0ec251fc6290cad167e13e859a87634a4c35a83b123521ad427886a10b3e292451f857f0c560a3c32b87fd0e82447453584d514c9167e35081990afe02c48ff929887634a4c35a91a907220ec418f8a8f0b3e292494cc0f913c9167e14186a10c564a644d1857f033a01e432b88070ffa201437387410fb2036c2cd80bd0b06167c51b52998d42066407c91b1252f15fc8ff4a8f8d42289454781990afe02c48ff5293a52629b294ac37322ad4a4e07c8a10a52316ec25d412f825e0592947c28f22394a36147833aa5130424944528b82261222944c4e9071617bc14782d70e7e1f8a943d1c304dd4a161e183c109714a0e2f782d694cb299407e89a2a5031a2c3438689050609f454d8ae3039a09ac137822f0316063c25d911f05e610bc151527f8dfe1e2a93ec31f224e1a243459274a3fb47f40a951ff824a18ac8ff8152a4f717247c7517f80b2150c8bf5279846209b293bc7bf0f65488e0e6826b04d21a549115275839a09bc911c18f05e1435e09f922321ad49ce2139102a4c30dcc93052718d861c8a937c7bf0eb949b68c5808aa4d71bdc0a952698a0a144c2f0525b846a496a902c6a30afe4812918d231082d499e1d0926582a61bec3aa5263817e036290cd219078d4986915822f075e06040c29226a4bf1a44903525d830a0eba0ecc1d924b70a5401651e78d5a479a19ec125067904c609781310059496610a826e867b0da419e525785ce0a8292ac6e50e05494e3d18782a4a304bc0b3524b8d121a3c3385229a4520614925524f8d5a18e4338524d8266059a925c13302c549261ff8f98a48f17e434d524587da490e2c484168b6f16dc34d425b8b12096a920c7bf0e1948fe08282d8a47b1a2c1375229826648a291dc575047d48e63208358a46f15fc91952358c6e135c3385233817a161c8b35231a3b60362917c64306b148b605e827901b148ae11786870d160d640c59206a45308bc913d207244b1a441ac433d8c560cf2911d11506ad488635183a1243f195c90ec7e90e9d167e05d81750b3d486e0ba9208a4331c543b252178e4e1b8290ac4d709e1484e31883ed094948461198578a41f043c178520d818a1062905c643097d478e2c291e2a4130e848f480d8853718f409b829b06b548162c3827b2409481e117826ca40b47b4901c7df0b3547c62bf86a109a2049c31483ed0cae47c425252018dee1c028ffc65723fb1bf440446f982a61be406c51fb825a12928fcc06503c144968928152a3ef04d425e51f58b0a105a8f9c629094947c63a58806a3df04fc32184bc8b3f0cf4112826c8b33167c33d8598a3db066c8f5c6a9074147a63738754a3cf138c8f051e5808e441a8f1c0bf082d1f7e3ab87dea3c3069427851df87da3e4a8eec5850b39476e3c086e0a3a3162412e51b388be46ca8e6c0db0dd2167237cc6e50df1471e3608760a37b07ec73951a9898213c28d1c7630e0946667be8f710816376a8c5c06100c6064a8bfc6c30e0945e60bf87baa2cf03642cd86e98dd21f7a8a6c01b0115451e1c883b0a28b18a43ed5143817e036a894c0c704d1448e07985bd0545442e3f4865aa1fb0e5c8e350eb878238aa40bc1ad235120561cb917e902706cc8d148118782451a407c1b32399203622f91bc90170e4c8e844a389ce128a400c40522cd1ffe01b91788ff70e3c8c54303872e466217fc30305fd1fe614191428fe70e248a647eb8ada45123edc4e722451f4e0c387d28f630edc87e47af878244a23d4c52722150e8e1c483a284b70e3c12d422d835a08b2115c1ad04550fbe1dc83ee8eb3068487543d1876e0f421ebc3b707ad0b661c682d8839706ac0e541c9835607220e3c1ab038d09761c7825c85ab0e3416a433987160ce212fc38f04bd08a60d68228873f0e241cf439d87120e721cdc3890735108e1dd842287a70edc1e943d5876e0f521ecc3b707b1107e1dd841e88430eec21044a189ce1282252c4e70949105e27584168dff1d6437f47578eb21d5a3a4c7590e911cfe3ac873e8dd31d64374417f8f6205fa37dc7b10df51dfe3d8877e8f131ec43c4474b8f621ea2373c7b10dcd003e3a5800e8e5f1d2c39747158e961c5236bc74b0dad1b0e3d786c28f3b1ebc3ce47938f5e1e4a02fc7db00bd1f663ed87d88f0f1f6c3c347b58fe61ed2399c7f30e651fa640087fe8f4720043d1477b90021dea3a1c8010e851ede40687b68d8f203436347a1901a1e823c0c80d0f011d0640687408e6b203439a47d18fa21fa23cdc7d10f351dd63f587748e5b1fac39646dd8fd61b723ccc7fb0f311cae3fd872a8e131fe438446b78ff21ada3c6c7f90f191a1640986848fc7205c34247e1901e1a123ddc8150d091ee640886848f6f202c34245ab8fc616aa3dac7e10b5514063db85008f671ed428047098f661402383c7bb0a011c163dc850082ff1c1c0bf47038e0a05fa37fc70902fd1b2e381817e8d8f1bfc0bf405f8d96017a007c6c7001d1b0e361800e8d771aec00746b78d6e003a19dc38b06750cf61c5833c894f139c253441589d61052209c4eb082510662758418884b0eec21251ad842646b21d6c39107590ec60d383b0a33f1a448cf519d8366)) (q (ReplayFast.packedGroup 6 0x182c8bd40ad832200e434b86d91852122422283930d1a0e541c88c6b0236070c0f3885100b6020436686d30dde213405680df053a2fac108862321ca3182056c6b9076e00e41c38395072e0e44080814b028a02b435b84fd108e2174425885507aa031427482f72451213601c80810da61bbc072884d015a0402428cc290d1a1a5c65f8bf50422188c63f8c4b0c26033c483484d81ca06bc1c9839501021b3435b884d051e21420e1c1b307260e541cb839103ba077c00e850f054a070c1938beb05562fb266ac60b134531ae6148395072e31ac0ef81e503ce014c00e8cd50236149c01c930f81024bc631292e78e1a06ea66ac393072a0ad414e8c7098d70e541c8853d18d632fc66a81e704060c9c6424cd58236016c01c80810d9a1ae41eb847b19aa2f8415a8c7098d7143c01c8527040e31ac973871303754b9e02d80390daa32e608d808098d70e4c1ca82b5053e319a61bcc2907260e541cb91a7079a00440098015005e012402681dd03ca079c286850f0a7a08fc1fb8393072a0a940c8869725ce31ac1dc8091261e4bc465f8c3717ea319c29381ad0ada06ec244870b23261c242d48cb8a61f0ee41c98395054a064434b8b7d170a2eac5c681a90ada149c24481bb23261c2c5d185a90e114bc602d8393072a0a949788be517d64c360d680e526171adc984c11b0d9a0202978c05b07260e5415281a925e21ae435b83d701ce039497bc479232631b2978c70b03760ad42938c7098d72fe415a8c6aa5cf2f0415a8bb698530e541cb8c278aa201c40f24c2387e60fd4286801b03c9307e00d80b8983715041e84c1989524482609c5351825305e2d885da982711b486a4be187260e545ddc0f30b7a0a925c0c7cd0b011b6634683950d2e0e4497392f717c21b646098bbb00622e0410b8c17182b188c8724c13a5ee2f841238c128db31b64609cc2918311b6697b8be10db2091c1c18bbb1826309c97b8be125ce305460b82171702308c06785931823246c41bc0f912091b6661392f125ee2f84973839307220e140a18241048e30446098bbb035a023c98486d9182a305c10b8b811846033c2c9883708161adc60d805b07c2307a60ac393072a0aac1628c14a613023c05980cf08162e041f38c1a98530e4c1ca82cb056230566148c15260f16cc14f51778ad645da97bd2f7056a3052982c39106554c0e22e83c6a603181419552ff8a824bf602d83d6a5f71a3434b8622a5f316a40748422a5ef0e4c1ca829f0b660b3461452f587260e5414f829d0a0e005488352eda5da0ca2979c53500920f32978c393072a037c072829d18294bbe1ca8391064d4bb634686970c354b9e9738c15072a0e441558327182d4bae02392e98a6e441a973c393072a0a7c14e85070b6600548838c29059a2f82972c395072e01940ee459f8b0e167a971c36d0fe54b861c5862b0f6d4b7e39a874ca5bb1aa40d0828524114b6e0da81b304d5122e21b848a8b6f16ec2db52d98c56195a93cc02d238649e296bc0b10332054a96ac5d10bb245f2969c26d04de08cc0e8851ca5a3138452084df2599490e0629242a59f1b0428052cd86e22c72965c13f0c8612ea964c6b10c3d4b1e27092c58d624782961d1e907454b0609292bf8c560cea95ec37d075d4aee2f7810905b14abe19292aea57313448ff52b78e861f8295acfbf1b5e07fc76b52b3840639ca958c533078d4abe3599126a3ff0da48ff52ada55a082c0fe8ed6a55b39d41028fbea5574aac9568e9503fe3dea956c20d040e3992955cd471af2080468a529786d24a5a954c11109114a9e1848105254b17ac16c52a3a546413430790d2a547182c3099050a3bb15648ee50858226122a078ce171002421420590b881db03c40768192a543109c2414b258c5618a4592529d8c52130c8b6529b833e0db4351830d073d4a4e1c9813303254a460998358a4af0abc92b5283839a09c2940c109250549ee2d985e0a4ab066435080b1246d44960cc86e70df64492914c1090bde05fc39ec73d05ad435e34390d69f9b495406c4b05884e121a3bfd29102720a721d8c3b1252615fc3bf8b0506f23e32582c3b125262a3c3bf8fcd0afe3e342628b49098215fc3508b0524522b8c05e85870b361f743c489f3033a48cc2019243166548be02c81ca960b2c6c09a8b0525220a3c19590e51eb948a6260813524520cc40e689f3033a48bc054824504d609a42c180bb22cd48be09a84c102c948a694e8a9b13e60c447be4fcd9f9a2c6c1bc86471f1213842ef927b16793f362bf86a10c56195c403874b25362d2426c8fba8eff0ec49498a8f04fa2b8c3bf84c5169204d47e68379045e48ba7e6c3b125262a3c3bf84c109962cf42628b4925022c1409a827d15c60a0c54d857f16364a441478fcd065643947e24fcd86562c6c09a84c1253a2c14948828f21ca3f3a3bfc3b125262a3c13e8ae30afe1a847e6813306f208bc91483590152189c3218b330cae2d241f688070efe103a7e6c3b125262a3c2bf86a1163618ac32b88070e964a6c5a484d920ea0ec49498a8f0afe2c6c31586a10cae201c3a5929b169213647e6832b0c8e4a042ef8b3d253f17248685281a50213c27e6c3b125262a3c2bf8b1b0c5609f457186a10cae201c3a5929b1692136409a828315364a74582828f252243947e65291a22a4a4414f529d82ca) (ReplayFast.packedGroup 6 0xf45bc4c298a82157a5e4c27d050a26fa36cc5b123250a962d8851c815b010c90c81ba80a702b436c82a500a52eae36b8080974f0e4c1ca895b051e253a5d1c60523052df636a85a4854b0a9410992e480a702b40298b7d0a4e14945f84b7d995614cc6024053815a014c36c46cb8e721b2a4efc28504fa2b6a3d8c4a90875169602d8080855b033c03f42a598520fa20e1c5130bb9014e0298b9f13be070c60282b718e1070e5cf85c118520e541c887b117ea30245f585a5055a070c5f68b7d054a079c97647b1973e30a41ca8397056e010c63387b118e5277e5f882b718c90a962a081af076a0ff45fc89df17ca15ac5e48704838717043468697072e0e44972821517d22fb430e85930c1a2bec5a682791311014e02981c318520e541cb82a5109a2e7c5f58c7300861ec63d881dd03ce06ec0f385410e1a1efc2af8593187d1ec60218065171a081c3d881ba973f0e4c1ca839717370a7c14e850f170b00740f242a587260e54152484d87260e54659930718c90a966339307198d070e1c9839519da4c1c6384053851a014c65581c3054a2eaa15dc099047d0a966148cbf00b630140218ce9072a0e5c62a81ff03761c4c36a807f019e101c1fe8bd519be332c04d89df054a079400880b90553058412442a58a1a44b20e1cce9072a0e5c15d81b30322063403281e50a1a101c20583fd19be2f5466580450136448401684a901e9014e02981c3054a2e5c9728215055231ea152c2a5175e4b9410a82a919110a961fe82a513be21342b58b8525ca08541548c2e909b0ff41528b9b0b4216a45d142a580860a945cf92e503ce21325d1c395072e30dc0f381dd03be4b9400d850d17460fe42548407174d30de0218395072e312c5d181bb0e261d8c1e38407081611145d38c3716f1312e02182a5072a0e5c03281e50a1a06ec38687bf0abe164c62884070816314c60c8bbe97370ff402183b5054a06bc38387151736079c0dd4b9b872a0e5c0ee81df25ca006c28683f7173d0a966148395072e14f42a081e500ca2e6a0e1c05318520e541cb8bf116fa2fd46068c0925ca01942a081e717d207942c9850f0abe1ef40e183fd17f1070e1da81af13be2f942b58c4f0e11014e1ca839700a6079c10381dd03be2fc4604801b0a1a0ff41fb8bf880a730a415281c3193a2fd46618043185206ec389870d0daa1d8c3df83c700a6164c6254053872a0e5c2af85650a7a079402984930101070e0e18bf118120ff45fc8541076e06bc4ef8be50ad62f2438285a1189f16a45fe8395072e101c2058c01176e11a461bc4a9013611041fc801d0a1a07925e4c0370a82016c3b786d50ec60f5c040848f078d1ec601b840b07fa1ec20e1c54100b600d40e14b8f8e2a06ea3d8c54100b61c2c389870d0d721b543df87b1010201fc2af819d017e164c2c8923093bf0e4c1cb89c58aee029411f484d83761c3462787bf05ff164c2af42a59966331c60680430a82016c0e1c1bb0e161c4c38686b90daa1efc1eb808109221582056c6d918520e4c1ca8397015a140c28f85050a0e14e429a81df03ca079c029801b003a019411f82a5109a0f240e18cc719da31d46068cf1187a0edc2a081af006a15ac0dd870b0d721c241eb85a908f2464c66d41c387260e541528397047e070c6338beb18e230b463983b70a8206a401a856b03761c2c35c870907ae168c97b41c387260e54152868d0d2e06bc2d2861b13be0bfc3058393072e08fc2a081c30ac22f944e287bc93bf0adc60249c58a820edc384856d0ad60fdc667484d97662ebc5cd8bab16fa2e145c6856b076e150430581a90b4a212e93b8560908f49042af44fd8ad61c220e1c395072200d48c8811f056e070a17fcbf518ce0adc6634227802a0f320e1c32b18c102b636c8c2903220e4c34683950d2e0e5c1c88c3707ce122405681dd03be4bbc029801b003a1434287853d0c4608fc15282ff185e318463f8b8f09fa070c11344fd88d60ae46454227876e0f5c3b881ad07260e5c01980e50236003c4ef8227138902b636c8c3707ce02b4222868d030e079c42384fd175621344258bb2933b0e4c1ca9306909b1504291860b0ac21ef43c682b9171a2f845d1847b01ce168c21144fd986e21344ce8395072213f419583950722439464244fd83ce00cc08d83950722051427e8bdd17c231d415a8c0d056243941088247203926763468187109521761eb84fb084521360f3844507261a341ca86970c0a186c2e7862308d60a7c108884c90ab108c428c6c10ed92136019805b02360204369879b22f631b415a8bfc908f1b64614868d030e2f245cd8847109711b427848478db230a465f86970d1a186c663884717c20ae4633484782360e44663860b13e60e4c4f28473108e137c50a484786c6324412382cd17e913f602d80810d9a1ae42a0814507ae11ec66d43878d1a061c27841c398fe11ec64140ad8db202b461b41458a46182c8c840ad87ce1a5c36c8c29032212241ca8391015a2e6c5d58145023a2e3c193811d171e30a45cd854100720e541c881e704222df429381bb0e1a1efc0a5d3010ac105165d5803901521a3434b8145029e2e9c23684671766186c5d1860b08f628220a2cbab030e1a340c68697028a2e8c233846b02ca2ecc30d8cd4828b11140c3818d08f6039c4ce810102ca1bb423687991766))) (q (q (ReplayFast.packedGroup 6 0x348a953c6a7033e4a9a9c3c6910d164e1a989c5c526250ec61d88b76a74f0d0415153a587da38ba9d1c28f26cd4e8634586950c4545e62f5810522f14e7e032806305e54e7629891d6a73743d40e453998e361dbc889539785c2078a9cac3fd1a354e4e2028416a54f4a9c96f839ea72300cc68c538f813209a29c6ce3f057237d29c5c5430abd44a63e09128a7071c7c3f547f5a7061fd29c4d18d00fd4e1e26f866aa70b1a2c34a861aa2df08348b74ec39d863ac42008eac9d870ff42038ec29e473c8c0f98db0a7071f642cb5381a7020c3c1868a10a7032d3418a89f09c1b2a6455d831b1369382e70683fd1c154dfe9bf8ead080a36ea9bfc40b07fa36fa9bec3ff1c214dee84e90bf07fe3902894c58f22520fda9b4c03700b24bdc991807e976701643ad87650eba43cc36b87bf176549e696d9278a5a745f496941d9836e0762919c27d246548260d09208a62b17e49b452e58a524c5289fc1ff227d32fe2908cbea4af01b492b4813a5ca204a408c39710214de622d936ca6ef00ec0dd51d78a4a475a663c543198d49160629244a42704b4909522d834248b2887c035221d30260fd8c08891717e424552c186d24b028e0c6ad23811ffe1da87fe8fd706b43f55375817e06843f991e901a94dce95581fd0416347a9b8c08f26df15ac115536d8a5e0f1a9b5c4a907f14da628d8519022200b41ee8488a517180494552bd83464af29b3c5eb05ad4d961bc9363845e336a9b0c099012a09b29afc023002a057405c535d85820b14691535b8312060c0b253598ade0fe29abc06b03254d5695592b38412083c95953538a8607229a8c2b5059a3fd29a7c2b5269b0b34807534b8b6e0a8a430c1b3077e1544898485f90be218428e5349833606840cf88f0a0ab415420383fd20c9415682c840120a94d1e9a380ff01f227aa9a3c99701fa293a9a2c0bf0b0a106294cc1a725314d0e34586910cd54d06355861aa67f11ec97c533d8b62110a99dc28301b54ce62d98bf8a66f16cc2ee53358a6e0844883533380020f1a967d2cf08454cc63b78712a297452c8b2532f8a6a43523d4c0430a4e11741e387650e2a1ea2996c045013202e2995c21325d54ca61089162a64f18943765325842a4672991d0f30d994c860d682550fd54c7e36b8770a63b0b6c14f531b848e19b263ac60b0b951f963f28c7489fb06b429084fca6330a841ad531783ce458a2bdc1e7220d156e2bd855aa62b19242e553138b8e2db2988c2db03b9211e42381baa60300ec3d451a78a72469a958d2b10eb94bde2a1805903f60722887c527221d4bd629381baa5e319a42f1527fa4fe105a95bd1c507d14ac63df855aa4ef085c8f24b598d721e34211842109f60fb41e84b5396b212445a942278a0e089a933c513088548c62d982a2a45f033c478425b818a096a8afd15f020148a624b921b8f321d7290cc631256e4a3a8d1c6a90739459e90e8654a27f00c40679085a5e20212678c2d1065933b61e1913e9767157c5d9807e99bf134405881990d420dbc142921b24cd336e321813f06b1335627983c6998f1494661c61303f2158265fc20d05fd0abe16d82af054132ce02e81c899331d0c19d4c9185720b3468946df8dde1b7a646c60b0929322e31b84b6990b1c2c0dd4c838a1e078a63ac5cb0afe156a637c57707f1319e92081ba98ab083473b4c3da2060a82618c54107ab016c1ea4c0d85b6078a604c543245d30162a0856098031c6435d4bfd810a02c40804bf985b60a825f8c60121092fbe11a813b06a52f86299804303752f060f481ba976f010c958484d909a2edc06f82b518c92ede5db884d01be2f8406f82b517812f661fe8bd897d7066c9334be1856a2f841668c7497c32f8415a8c7297c32f8415a840718dd2f861c9839102c22f763348384976f213406f8bb7056a318a5dbc2c710992ece13e81c8909b037c5f5884d05622fba426c0df17e221345f54b938d1a0e5434b83910c360caa426cbb707260e4415c8c0d17260e140b0884c972719a4426cc01080e3022364c5050a26176a298c6c90ec9037e298884d17262edc5f08bfd17e20e4c1ca8397053a0a7c06f80230b42144c11f8be5181215ac5d983b500a606ac382854318092ece2288793084a127c1fe912117f12e4e4268be100a606ac1c98395072e267462a829d053e4bd401185a10a2608fc5c98c6717ba336c61e83b5048e11442b58c99057a322c10b8bb3190633b25c9c2c507260e5414e829f0a260e5c011823f0b424bd462a884d17262f1412382cb19192e4e2328c31048e2e4a618c3b500a606ac5e18bbd042e15ac5bc8c8317a92e4e23283b500a606ac1658c771862085c2b58b93192a320e3ff8543234531564ce8cf1195e2f642328c55058a322262ac3b500a60e4c1ca829f25ea144c0f3821718aa2ebc6748c5b187601643ff854304aa1d6c627d0f303912136426852f0a5232ba426c393072a319c295930719e114c61468c4f0a6614c44264c7b802a008c05c4c6d8b420a7a627cc4f133a0b346764c6b80460a72633c28d109931561c983970575314e2bf916698a3144c14f4c4f989e010c029854307260e541cb82cd053a0a7c01185a10a2616cc11f8c3d18a21ea462e4c51876a014c0d5870b0e1215ac6784c4f851a0b344264c4b8c26158261bcc37006e00c45e24c37972e) (ReplayFast.packedGroup 6 0x160c63d829d253213044ae890511fa23c447b890911f21a9427592e18b8a4b824aed465286617744ae942d81f2246a4aec0f912ba244448794b10c1650b2a3bd4df12c551a694b8bc9298e1244a4f943f0b8a51a4a3b9103221216f4a3285dd20a25394827547798f6531ca5a824728660a848b09476a8d34a5c5e48491293e1a4434a832b22064a2c0898549286651942c785dd0ae2538c12381bd28d202e4891809706b1539607c85931235538e1f2821d0566538608d8c90a9bf25e4a6ec27b12794a5e8cb929729b70dfc8ab5297a32e0e64a5280a929b206748ab81a706ba0dcc1d8827d2532130494b54d981f22472a6bc2fd160d3f167e282b51d1950fea1f896ca6371a44345931aa9ab0d9c58c54b58446086c032945c95832b0414294b4a9a70c545e4544b850a09e4a2554d1850a09e407c8a34a99f09ec48654cd892252aaa65c0f30881532626b866aa98f531c4b5831511f5531e186830f120d53161c2824895832b0458154c394a6530613e8a2ca9672d3c13e8ae49e833cfc79e83fd1e814f4e02e93d2929f2524a59894e958309f456054bf86fe4562a5ec36d06d6247aa5dc49315b552e635386a512d152de41a827b105552d613c8ac4a96709ec49a543f928e09ec4c55297946e2b5494b8afe92bb160c4ae80f9121e50fc48f495d923a25744c68197252f1a8494b54b18afe247aa57c27b295b03e448654aba952527ea4f893ea95352a413e8279168152a656e828515e5527e4b2827b12fd465ea4f9197169a09e457d5197a1b6465aa4fd49f1311529e4ea827d1375529650894a1939609f44834bc9a9422f2447d827b11e9528e4b49435123552864f8890504f22722a4fd0db12d5515e63d8c1f01720454a2b549da24611c2a4dc017004a02e260fc011183d526663d82a284bf031412f53a78d321a541798193292a4e9aa4bc3651635525634c93df81d64f7aa49ced1056a401aa48c0f914dd500e9189402a91f0bbc10a82f2a91b440c195548b8d4e0e7aa44c5e10cd5521e2bf90d0a90b15241ef54839db6520615c8e88a8f716cc150546da8be51eaa31d46316320d945294a65a8da2992a3fc0e70d7551f62a08cbea22300d48885473a8c651caa3dcb4f06e2294aa3cc571047d5196281946480e7007c00d801103a6043c0395477a8e251d616582b11fa151ce5a78a5306d22c62a38d01d05723f12a37c9d9051e279aa36d3ef28d703fc50152a9a83e4aa2525c35f06d60db4525546986560844179527d8b6649f2a33c1b50362092a715ce2b0a920fa2a32c5050b1d518e1b5835f148d517ea2f827b28c30dac1b68a38a8bf0dac1b68a6ea8bb1a64348868b28a1516e1ad8384a89f15bc1fb542fa89e50baa2cc5b322c1515e34c9455812e02540c95453851e4a02a28d19b03c9513e2a58220a5c317ac970544d88e211dc2d885dca4fb49f423a544b89262bb2a24d0e725b1511e345911aa88b018c08a544381f203f451d544189be4a62a1fc5eb0fe950f63fe93bf25b110b626e842ca87720a4184881aa8734914a1bc7890ea950d60cd836b073d10ce21985bea867143c289858ea84b13ac9098631284950c62148486a85f079411047f58d4a17142bf87f50c2950b61479010a85706cc0db82eca84f044ca135429a246440aa13d1b50b1d4b86970862b06d21ff432a54258f461f829bed06926fa4172a11c1a7255d10b621690eca70f4b549c352dfa5be4d9aa10c1cd06464f2aa0fc3c3077e120a93ec1b7078616f428e47d3863e49f40e687d2a7534ea4648541d8b621782a0dc6690bbd50662148482a82f1474a0ac42922054dce9b982092555504e00881e4a823032c0c9540f8b8e1714558540d8ffa461a9f3c48927ce120aa05c0fd143d502639c82d6a80f08040f48d34a80b1a7c94d836d0b8a442aa01d12308e9500610681f303fe393a9ffc4e724314ff6011801d01954fee08982f2a7f303e407e8a62a7ef12444955219871a48629fac3210c394ea610681ff27514d3e9a793a9a7e63b62648cc9127514e8e4a7895b020a4e8a9f9c2b9059a3a1a9f8d39919654fbe07c8a64a7db060425d53eb89be11da9f4c32b04354f9e0868440a7cb3acc0ff8d94a7c704149b346bb8c4a1aea9a8c4bd096e04e48c947ef8fd21fba75fd3511d7d4eee08193baa7c308740e6832b04454e269c48c28a10b00d484253df81de064a885d10b0e9d4f761618e071bf60ff46ff504b8c9e192c82553db843a4f660e6832aa7af0ff467e912d1ae54f5612a8cb321ea1faa9e9c54707b14f4609f813708814f3e0738422a79b039c8635383a70606ea367c035221e016c36753cb82260bc2627cc4f0e152e065c0870ea7074e0c3854cb38a8e32ca9e4d0bb1c7a0ffc84c52e78e564b9a9e3c19b06de1fca9e2c2b51ad1403615a900ca787046c6c54c918372324415a8d6aa78300fc0dd53bf89824a629dec2b51acd4eee1e78488a77319a494c53b7a38a44f413441f1841607c4727495192a20c5417e88f692a3254417d8906961f2c3c18a82fd13a92c3e58782fb14214ed618e89f0a76701b40f14ebf9d7e0ae473f53b189aa4a626e2ceb51b8a0ffc7634ab5936a2aec2488ab4a75f04fc1ad4ec39d863b1c75a83fb1da54eb603881e0a757343c0fa8d1ea72f01b49cb538f818e4e3a33ac54325ee19d42af53a99922)) (q (ReplayFast.packedGroup 6 0x53d4732491186da1a8c8b3929a82df15cc1f9416d82de05b44884e178ea21d3439c87411c2e0b5aa87cd530802353aa86d4292211542e7b88f79080e3df2a84c2bb0491541e0d28166aa0b06e412855038d0e1a3c30d55018d1e19749a054ff8f121ca2901c6a924060e729c4c05b0b2614841069388894b0fb42c286a10afe131431485970fba1d2c3c484a529fb05d420b54fb81ce03947f054f994362a741b48a84a99700cc981525781d6495a92ac27d24a950c629994ca92bb06744ae54218bf250c29f1c5f728410c2618493e2a83317e4a0c520d8b1248329bcc03726f14dde2969376885b18ec21653cb8c024f2a9d6c551275953de2b7912c89170434245527f89d649fa715d45f1c5507ae77681eb1ce553d60f78ee0a9e7183c3098fc0a9e311fc22154a988ba52a2a77cf6b05723f0a1a5c0a1069603bc0a0480d88ba2032a76c1890975501e23184611f354eae1408aec9c9b501c726820703da3c728ded3ab237953ae23391a68fbf1f7ca344f3f8ad215ac79f54e9a56a537e6ab82071ce9343e6878f211dae07b46d74d0f9a1e34840f78d369a1f081c68754dd8a92163aa6cd1eb0fbf1f7ca3250c58896116486254079a6634740f78daaa80336dc0a78e709c9b3b440fd8e4ca7575004a0393aaa9ab3b243f58e60a9a329e4549827b155934d6406845f088e3b3a694cec503f6392a687ce5103f63b5a101c1f70406347c68781f91a29080e101820503d634d2101cd291af107dea68820f03ee080c72754d1a9a239140fd8e94a9a3081c0f68efaa99714ac2928ed6a987149c2968533213152ee2a581e0a97311947e154b587fa39b2694c1ef1a514da60fd9368a953117c7cd51bda37a3554a548d10a37b52d48de8e42a96b081c0f68eeca96735541028d10a953081c0f78d26a94f3acc72481fb1a315296a528d891a2e07bc69554a5a94a3a940fd8e46a94b07b41038f02a197432c84e8449211d432e223845b2195528e02d80591b993c5602d80591e29527e2de94caa92314ac8a0546d81da10f2a34c6a907455196354859aa8bf0efc1de83e8a89303cc23a5447845e04cc1bc8358a86b08bc1bd8248a85f141c151542d833e066c4d1540d87860ef423853ff86be2caa64cc36d193250d29d8c56f07e54e8e400945f06e2530a488c91126cd1d261c585eb05fa0a3c3f1873f0e924b869b38e1782e60cea400d4df050a52ca26dc4db0cd503c670b80f1100210342049088a52f13648f0510ba1ca4f7264cc4d1221531e62488b4493f3177423a474386e225b2004c00907ad182602e81ca82f71824345817b257a2f248cb87430926446c4fc47438d164af48cb944728d11b1e1b694d48c131a2ca48817b82f6515c18f91468763106c8814257a8ca244c1b4895482f7160c12b835d0c120dcc1bf86c707621d0ca53838d0bd60bf463c89a113c6284c147862b0d3e05ea63cc27d132226f44e6828f0c564b0494c8741098250323a1c74318f203e451e4c7984fa28ce07c8a288e87160c1c683090bd628cc07c8a6f148e1a7c147862b27c61cdc39c87430f7205dc19d4a338bd6160c352827d01f228ac2498a3127624ffc519491199321cda1d8d4a50732244413e81a70761244607c8a368d8f160c4a886c71222241447b88f111f22424352838d0bd60a3c315817ba5821d143a187390fc205ec9b34911922203e44874911a85a160c36385eb0d4a124c94c80f9122e244426a93ff1231277e2bf92d88d8f5364a524609a9762f248cb84930c121244a4f86c709be51da363c68b0d2a13c40c1848907ba0f94a174609a87e50b4970857f04f65014268890c867b512419e42578c12455c8cb8bc9129e0cac12b86c713be124c94b94d11675277e3049157232e2f244a7832b04ae1b1c184869529be51b49fc85c51bf240740678d6d092252a41f294b528324582363d1570d221a2c14294c30926277c363921929652b060c184f08d8f0c241b880b11bf1095e8ab894f020a465c184838d0d2252e44ae8ac1294625a448d89430ea21d341b58739254e31e49f193a304ae1b1c146812106ad2b068ab91970926537494b8ac0a9bb455c8cb894f06121824a1f85c504a206fc2bf94330bba4142560d4dd12c5253e560894ea9cf0d941b38a56a9cb13648fb5015a026406c1fe901496370db41b38b1aa9c7011405c54b184460b8410e542f865650baa32c36306de244281fd03f20560ff4828544ba86651942f046098d16182495e8bc9232e52c4249911b13be512c59d54b18c121a2ca48d2bd179252448cb54af82c24782a48c493223651da304c60929b6515ea5d8bc9285a2f24a5792e181f2244a94bc6910d16486626f867094d3277c4fcd4b1167525760cf8197122518264ae94e30c12455c1b98247228e0c7c0d3929703ce160c60f8c7b28ba0a7410e804528ae11e494c84c107ca50cca3285dd1d7e29a44f189a113f2284c4ea84eb0d3e4b82534d34f04fa5392304d29712ba538c0f38583183e31ec2498491228e455c94c831f06ba091c1b9945d043a0a741f2943328ca1774a739491269e1a7c30480f914ba291c5318a3d09d6486426a8a68a9cf09f49a78ebf29cb182c2c993f11e49538ea5d895ca9bf52cc13c8afca9772f24a6880f9298552c613c8aeca8d30a1413e94ba92bb51a494b915706e6451c18f82f50152) (q (ReplayFast.packedGroup 6 0x241c14289f306fe16b433651b1a3624d9c50a51b1920e285450886a1050a0a0c4f989b722ae0dcc1be87d306ba27944d189d7051e4b043a0943c89c74e244f984e306fa27ec48380bf14224e244f981a70b06268c0cc92892362314c50a80ff2382280a629c6a118a54a260cc89fb017e4e244f981a709c613ac508868b0b061a54141912706e60dfc4db82f513ca28543e9838b0c56049435089d7051e4a249608a090e8e1e240bf93bb26894e26271835d142227ec2c186a9120e0a140d080bf21fe54649da87550f124e4a271ca110b06455c4f984e3142a4e244d1942d06de4e6c48393b5850a53629cdca1109c615fc50a53899422455c4f984e3142a1a442c1944713ca15fc1b19389050a241a9c4d4d90342241a271c6910d164e242718670a713268c8cf84df28d54d9e2bf8a10a5c311dc9b58474a2b3044c300910905e60734198417188da037629a83cc81af035c0b880dc97d71a8c09384c917d543fe05f92dca11f17ec70bc33105e131961fe90fe93ff28046328a030d662a3c4cd81a7252a27748ab914722560d741bf82f513a2281414786a10c564b043a287410e721ff494089ff0bea13c426086550b82186a678c67d067531968ab8a8f13360dfc1b98a0513ba1714092862b06ba1a7c547899b11fe0664632958a995f18e48ac4cab86fe553a650c2b91ced3276289912c93bf1a844ef4c65951e13444cd4c4f8d664af2623c5030a1e178a61bc60519e1017e1b3805e98671dcc9224c01864217dc3114bc58372550415a8fe8972f14ac292852f21a52b1618c93b49417284418b8b4c918323042468493141523065b384911409211e88190e88fdb04c40b1473198020722156c2ad01be319462388470e6232bc1c98395072e32ac2c98ad3051e2b12156cc4700a61fb44238c33195e311c39893710e461b54054805311822e5c61b8059055923064238c33195e311c39893710e421c640298cb307ca3272423ccaf07260e5c4e28ca10e7610145e247ed83ea32aa39dc0a904862132398c05304aa30ca383c45d0896423a376c14f02a237722d5c1ad011e1ada29fc2fb129d13e6067938889eb11ec97f44b58b461092259c46508a2401219cc04d017105b6047816d09ea13cc16ad39b045505b60dd816d0e1613e40bbc71f045505d62938207221e4904602416d989e06ea095c4b5096611c2094c9b501f2288a02fc2fd051e17ac315869f0b8a385c970816d0e621fb43fe87f3059e185432a8653007e06a422c852109820b543a292c1223a0cec19c817502e605dc094812b0ad64d9c3a4873b0e7e164429f8847040e07bc38381010dd61bb43cc849711821c2435b85ab08f6017a383c49111821c1c3b687690d82565c3d948c1a5322302383d3e90f2a1c1cacbc4210b554fa6392800f0456017c2c483d0908f00fc42342d58b8a18ac34f828f05fa4b843fe8655098217ac3f686150e620b3c70b816d0fe60b44302873905aa0c240f79597038a06e494c93e8ab2f4a644d6416d85fa0a3c0b652e18e6a1d049705595826a069426c81668947130c25155938306449aac8c5f50905563e2eb85cf0a3956361cb858d0d35562e05891fcab07135c3e5413d827a560aab2c0452ac9562628985e2ab0f1ae41e851fda3fa1952ac2c13f0c860d5aac1c13900594a8621394192542121434785fd0312044428e83f1097d487e90f839ea41704fc90555818c7618fc28e444f8a5e113aabfc57f196155f6026957b813602e2abcc04b220d55de22b8ca6aabb306caae8c8caaeb5584ab3556b8a460104ab5557389d6139c049856d07dd002e00580b2aae31ac4a954c8d89d23232ab7c60b2adb117c24a556b89d2116c305921b878e486c24a55698ec21e6caad444f889e55a28e3d1c7078d55a61e391c72acf139c27485a3083d559604d802caac713a408d844b092e5554ab0c78d0f2d557e4289554aabb1e6c3b6555b8236125aaacc03300b232e260dc4eb09d2306aaabc79b092d555627384e901ce1082aa9c05b07a555463098564aa9f1abc1d5554d803a074c14e4bc18a662f02aa5c03100fd55263b895478e2a443aa7fc64b0a521602062c0c529fd55161ca85f70d3531be0528c6eaa8743740f25541859a0ae473e553f8b6e0a7aa9ed53d11b6171c477553d8b92171446c553b9f763ea42028de68b6b16e42da869aaa73031c13652e7a5ce0a1a3f7c7ef230d16b62d785ad0d3554de29b85e2aa6b18e41ad55338c52130c32851d1818a4742a98c5f30be21472a97c5850b35549e0d09526aa5b0d748ab552b8bea186aa94c1a100f209fca93d2c301b554961429468a9eb18dc319868f268217542e993e707b644c2a3bc5d5268136e6355866a94d30ae46dc49218572395221cc5cd268102162fa8488810710e425f4001810a00040414205924229f44978279153107e6534947683d753d40f5820503f2390aa8fc54d0d35522628285132911503ea07951e94eb085c8b1492194ea0a1413d892094eb29d413e8924aa471ac427854898c6a5222a90d2db005a470c032826eaa3f2abc2e48abe9df72a6c4988285157507f60f481fd1df554760d094d8a67b11dc99e8470aa370d9c1b68b14aa3306841d054ff8b12490ca7f825caa2f4b0c06c55158fde194aa89c5b1087554460d080d523d20e7aa03d4071f2a11947de54f59ef6) (ReplayFast.packedGroup 6 0x1f947b04b7d8a86330a3f2c40b084a15dc3e381e71fca14842c995508f2710942058fe5081610942bb81e70e2a4ddc73e86d70e4a35747b080cf1abe0004779811f04223f1a392c57703ce102c21283e51fba3f942a087250f8e1c549bb8e7d0426359a392c52103ce157c2c98f608aef102c21284051fbe3f945be8d5d07ca3f742a08d611fc211ec2bb879307ae001c1f9849f0e4a1e547434725884a102c5be8d5d07ca3f747f285411ac23f8423d879307a235947798521001a3fa439287150fca4c049958e7c8f2710942058d651de63d8435c87bd0ee21c54212840b16fa35747f2852107ca3f746b08fe1001a3fa42c99301185239f410580471a7915de212840b16fa35747f283e51fba35847f0847b0a8210147ef850d0aee3ccc741849f1aca3bcc8fc825326e21c8c3b7879307ae001c743c44b08413a0e202840b084a3f7c2bb856f0a1a2df46ae86f31d063a166b28ef29d0709b48fc4d65881610946b28fe49cff028c1fa4e558f3612526b0c425081610147ef840d1fc612a41f9840b084a0ab46b08b7d1aba10147ef840d1fc612a437980ed07ca3f94286851308864a2c8ce8d679de635966af8f6096fb35842058425055a10347f184051fbe01d45be8fe109521bcc07683e907ea0fcc051851329e2064a5bec40b084a3f945be842508160eec20d80311fca10147ef87c11e66211c0d6808f1de607ec02c930929f61ada423c847238902ae22580aa9ac712c40a04d61884a102c20684ef1fc5357e212840b0b2614842028fdf03ea150c2af87bd0e3e4d9c3e08f329a7b4cd47e34bfd88d250f25becfdd1ec213e601884f88fcb101420584251fbe03143e093711e651ece2b984af07f11cc6aab876c8de7027c1fa45a1a63e169227fc47b1fb912d6257816e801b11ec2a083b70c1611242d186f3001a001c1eb876d0d721da43e887bd0f66156c2e5442589fe10941f08ff0884b10342028425096a13fc2d080e70776106c046844500720f9c1f08d5f1aca3fac74180a51e6a0b140d691631f92079c1088f631dea150c02c86f184aa1cc22d0ce5508ce565a27fc425088a00e427f84670b421bc43f283e71a7a358a3f2c0e70de7168c2a0852908f6182c211878f0f1a1efc3f246f1a00602ac1f38d668b43109427f846708da111480280ab0af70f9c6b544ff884a10342bd900b08d6168427f90008af710342d0840d16fa103425a8013007214e4803811b0af512d62128039081a12d42828bfd0de6119c235900b02360f847f782cd0de23a12379c6f31ac239561f08fec9ac31bcc5fe8039200634f627c8f648de72ff4212840d1a7a13fa055c11b01ce0eec01c80aa89ff046c07383bb088a00e41f08d650157016c23d8d6109fe13ec1eb87710de61b5c0078101015601f26b2cfef08da3fd269ecbfd01ce12d421284450072101429482cb0b460b341f08d3d1ac23f547f882c522c63f240f382111ec63bd42c986750482095479a4d618236039c01c805b08f6108cacc87949a7b3a0473f85771caa06b404783bb00b611ec007879508452ff6212840d096a1684233846d0ace111420283e71ac635846b583bb01ce15dc29485a307c234f46af81ad1ace11ec2a092ce8b430f9c6b244b5880a12d421285a108ce0fdc7fb45a1881a10142d04b7d859a3a12378c04f200e15ee2bd8144896b101420684b50b430fdc7fc44b5880a12d41f383f71ac112d6212846d088a101425a8b7d0b46039c23d85a10846214497f44b587c21094222846d0de23a1c0738039080a3fac7fa83f90236127c25a879522c61bcc36b81e717f93a1e2028e868de31094236844502361bc49a64e8787ee3a025bec3f71ffd1096202840d234e109400a8023079a141429a8b7d1d0e0b347ff936b20153a1e742936b1d012df62128015234e51ac1e683e10a6a00e408d8e8708962df2743ce83269d1096ac595492b121094a3591a707c23a0c74382c71fae4d3c334959b8a6a178a741c03902361bc473f8e8300b611ec97f80e70ee2566637986d7020202c403e5549ab121094a3591a7080a464ca1684792a915626212946b081a5664800919308f25622accd58908f6565e1f08feeab171094a3591a700721014206811b08962df48c984792b1250b4aa4ce8107c23fecaa48feaab13469c74283e1200e3fbcaa4d54925fd2df68d38e8307c2400c7f6910f040e2df43894425880a141c1e68013084a117c22595891fee16c47ff5085aa9230c2212c507079a004c2898405084a16861fb8ffa884b51ac08d8507079a004c28985a1234e101420686f11d0a3a041fc83e1093e39fc212936b1d051096073842510a213d2378c5210072443c1038713210a1bc436a80b10102001c080546ba34e101420683e71a2635946b08c910a6a05c4009946b2b13144c1fb546b881a359416392f11ab550f62d8942d8952110283bc2b5058e3f6a82cd07708ca41628f4d1e901ad1b2e08286cb061148ce0cc80b124654fa61b885c50cb5054e092836902a54eee28295888d9f081c367539ba73624cc1428a9ca7370a04141896ca71311b4a0d536784aa4dc2944c46d234d290652594e7148146c612a92f693cb0dfc1d744e3942246c42718907050a0a0c4f989b722a249843e9837f134627944eb829f06ca0a3c7ec85931fad138e8d886ad236218cc50884e3072e))))) (q (q (q (ReplayFast.packedGroup 6 0x218a404c6a31222195442288090eae4f1a27fc629122100ae28c85090a2a1444015885f077e13fc6de8dc11f960ffc1608dfc9f970efc1e082c1205937061de83bf0582407a27fc3bd07820f0c23d84ff058237026dec3bd077e0f047558eb907fe36f26e0cdc11d5d13fe1de83c1078640dc70083ff204500ae28c8509237219a42ee8fe1005613fc1e0811d1f9500ae8dc85190a1219a42ee802b054247362fb8fde9fc303e4963887c9f9737bc1ff8fca89ff0ef41df83c309fe3f828a5c49111b137066e083ff1d8141de1de83c3101a111428c850925e138be2fb82ec991704cc1a949f982c202e2463c5190a12177496385e282db00ec0b648c38d660eaa45cd14b037522ae23a866908e11dee88683c68c131a3c343861e88df151c30441f18d1e19b20f5c1f103d50ade1f687830ef6103a084c4d71155008625b846f02120adc5478020916f461495e86b3065921ae166907680430b4401085111172078c45b886a9173146428483bd0786451c1928883108a124c43d84df13f122de2848019220e46948de4889833a01e499d47d38d4a1f4a15bc109096e0adc23747d3817e1614141855923990ade15b8a8f10890e0617181e2856f22dc15b88b90fa646944618381064222221c0c5090032441c1c0886b00f20c4468a82c7059a35b43348d7c9187454444148b9856e0efc1e1888917e245444634889a2a221ba3e9c7d310de229c438c1a3255d0ade93082b7151e21c215bc5190a1200ac93082a3117244ac2ee80190fa6441c8d288c3110623bc444837d06ce36346ad82b71a2d230e28c85090056498415188b92256177400c87d3220e0efc1e18bf11186124447148c386ce171446188c7892221f2461c37d20ee3aa245cca8f10dd042625b846f117203e445b8109017e2162084d261116e1304084884f0fa64694429812510d20da431581990a3200ac28480190546441c89588670bba1a7c2e28c9123fa033c5e28e7682131d1c9308109024a214a3a3c4eb10b10426930838d033221a4429810902fe1d1c14792c08213146428485150a220efc1e181030212121442f48bd8d2a09aa45cd4db096d22de8ab835d10721ad441792bd06fe208442188b701fe20c245bc4d523e220ca237c4b7151e22da1d6c5190a120ef41e185dd08dd0e060d18381075922de01380190172562245ac687075d22ae1e083c3191521d644280f910d1215e8fa92530fb5054e0588152905b170ca9944b7905a22d4461802700320f041e195a31156479c43a80b910ae22f431b84d7096d215e41680b10b0a02fc1df83c107860fb40938bcd24fe215c0818107090a22e2455c8b511860ef41e088c70d4215fc4559597116e22f41f69088915720b4013801907820f0c43a80b909a202c48ff8e2f11560fb4ad048b7918615fc350882d116a02fc1e09597117a18a41f684c523ea42e43c184e10fd222dc22d8650ab2f1364acb55a58dce035aad1c19d10ad568690588bcab3f06240c18166ab3b17d4a0f5599830213c2acbc1352509562e2c288c8ab130ef41e080f0aaaf02fc4645551877e0f0c082810711422fc44695549a462448c07787caa2570c842fb82ef030644aa9bfc5b9087537169bf8dc4aa830c7418c89f4a5b318dca3b84409e2f3adc160902a9d5b3a9c166907c85933ab416490769d5b0ac41658e8a867b0da419e4e458b6a1102674cce908162f52709c36325b1333e20583ff199d36fe7098dbf007a3ab2709c03b0086384a0fec575068e08fa0f8c1fd03e2391277acf651e2e0ffc6dacdb503d23bd26dacdd1040236d23f2d5410fc92a0618682fb15010a961df83db054a34f2a7dc9a704fa23ca79acf35075d02b629980aca7574eac141828111f553c62d885e2a99b262c13f8b4ea9870a044b149a1a7f203fc4d053fba7f626d2a35c26304953beea278efa838714140e1543d923609e451a5431998603cc8815417830a1a2c1364efb8f8209aa581cb0305f63bea9fdc90504fe27c29d5c8f3135a0a144da5353821a34f29a6c6230d56178a984c5b108814c0e04e809f0af14b3ea6194311d6a148475951f98b9a174c28e518586fa4612600c6b31801276e4fa836713b5401e8cb94cd179140168cb8bc9092607e277dc2f713e12b1e17d8ac693133bec4c48283050225aa4c4c98904fe2d32801d0e904dd3fe64bc8ff91559400622e845f20bd3fe613f8b3a9fef0a0c1428a929fe31a441354b0393aa0c345814fef8a4a4c0a2a6c54d0bea0f7a7f6c2550ad64d4c002822a9fd7085c975453f8a7e2f227efc6b10c453f7627189ca9fab3f540fa82011ca13f5676b81e91e4109ce7ea827504e6258a7ead3ab15b53f2625484749ecb3d9472481f51d653d9610081e91e193c5e7b2820103d23c5a7b2cec503ea392a2bbc5130aed3bd60fa8dc29d0f0efc1ed94168ff31fe477a8e869e6b06141374ef584ea09cc4b44e87928609fc5704437877e0f6c0868487086e1472722c1fd1c8a07d474a41fd840207f2742ce950c163a62741c251013209224f5c9ff13d5359e3588d658bea188a6b0c6ab0cda357e34793409a7b17d42434cc38c024fea5e2c2b51ed91f965e28eb68f2708dc392c64106b515de1198814884b1e4c212840b0aee39f47b0852d084a102c3928d5d023644fa2bbc577084a102c3f28fc704223a123f2c4250816) (ReplayFast.packedGroup 6 0x39ba3fcc5430a4e07bc2b047db8a661494739455b8356150c2ad87088eb301043ac47bb8be6154a3cac04101ce1d668af83c68e8f06140c580b702c90e76351916707391bb637691be8e8b1ce4a2942058ff2081239acde31f26102c7d646bb9ff23fdca6189288cab4eac9fd45e7801e173c2eb92d28bb70c9465545198b0e30cca3245158486088a288c759242e1fea284d0f522c913fe2fb82f0897f1acc1b983aa896f3eec6328fa8883b4dec718908b080a38721dec38b0d4a0ef21e1d05520d241741fd907487831aec04043bf8636067ca9243bd8b0a50921d9d10518090eb61ba8c8a80331e243a583ed29fa47ca007c3bf078600642428183001e507c084c68909e103eea04874481d31abc4f2402b88ba112c84640278b0a4ed200cc00f0a32142428a85110032217c01391e7258a0eb4470849311a5009e4518019801e0064013940d25321ac425b84f126920e240c092850056123c083879510f500ae431885b01d22162013c00f077a0f0c0138867091a11c442d4027801e0ef41e18471004d0066007801923ce0eb4013885b091a219a013c48f22950066962800f801e009c00c802b09c202e2015c02b10fa003c01380190172050cacb91e710de216c1de83c30e0e107407488e90afe239a074c3ed08ba0422015c5190a120ef41e1959d0056050c27091e70bb620343ed888281833dc47ba83fd1ef900ae0078027003202e2010d17b08f603a42d495610845003e015802109aa137c00784c10a32142428a85110032441c8dc85c122c25674a11885f11c6237427f84b680570084015959d10e900ae1df83c107860304469885b11b2507c24287352aa21a3c0c4838d097e20c446a88d711920674aab958b07da1f6c93f81270055030606088e110ce03ec1d940c18a32142428a8511077e0f041e1849310be507c24287350bce1a3c0c4838d10ca12fc352881b10c621643a383ed017e16148fa87870d0a18a4434865500560a3406044a184a2092c1b9823e801f0084007441d91a215fc4664109877a0efc1e083c31051008620e810909c2137c26a8021094221e2010c021106620e442183ed0afe213a010c02107da213c3dd80b1110215fc44247bb877e0f041e18e1f08f638a2010c87f11d200844734109820e123c27484c107820f0c46b886f106223240cc80b1017e16143dd88d52416042445688db0716049490081528f77049c1f68bcd24fd10761e083c3103621643dd885b1012479c084884510c602c420e83ed1c51202642d8865077a0f0c434857f0e0d1eee43283c109c2137c26a884510d2218c058857f2749003e43e959d0a3214241de83c3001e00ac3dd884510ca21a4270857f10b6176c86547bba83e1a241df83c3090a0f040c4868f097e1cd41c685e72b3a0ecc44187db223621fc43c8881110a208427383ed0d42161431480bf0f761e248fa47db877e507c1e083c3090a062434784bf2b3a146428488d51192235c46d85db07da12942bf860b217d0ece28c8509077a0f0c22284930bb623bc44688ea8057479c26f8845076621ea007c87d283e0efc1e184850782062434784bf0e6a0e34081802b051a050c06081970766003c26f879591aa232446b812707da562c93f80bf1061003e43e814300560a3406083b3283e0efc1e1848503120f0434784bf031e040c34a87352b3a2fc426084a1001e23a447388330043495466f80211131128646688d1105e495466f80211125003e0cb838d001d0ece1df83c3090a06241e0941f0d1e12fc22280fb09c903061df941f07820f0c24281890d1e12fc39a838d0bce567426083bd10ce218c42c88650d4a1614a12885306ae0d748f8886909be19a4406885a801f0ef41e083ed1b7e049c27383b3001e1e9c3d587870eae1bfc92180bf104e20eca1d8808801f049c0d787db094219fc07492f924fe1e5406080c3001d220e46c84e1110521f6452887591a6228443e91e711c60ef41e1887511bd229627088a390fa228628c85090a2a144407c885e911b15fc86548758afe231c865484f877e0f041e1884e90df0efc1e083c3091e21ecacb91e711aa236c46b88c90afe0fb4427d0b508f6428a015c02b04a120a6841847b20fd202601093c729160d8490388b28e6f0fb48a24735877e0f0ca0f86892b3a2fc442788a70926228488d84df114a20a443788a919be4954010888c8cab0efc1e184850782507c0c4868f097e040c5f8865501f6218c4278859071a479c43288451036161409383ed033202fc93f40fbab3a124c8f380fb110519561df83c3090a06241e0941f0d1e12fcace8bf11142236442d88d5071a139c8f3887b1062065c09395570d9500ae26083bd077e0f041e1835d20ee00ac5f8941f090a56743478189097e195433484750e69195628c8509077a0f0c2ee84751142236442d88d511b654f418486290d3e19543f487368057202483b802b0a3214242f188db077a0f0446b857f1b8a0b349bd4809a0ee00ac39ac85b23ce03e443d402b80560bd428c85092372170433485dd101221d46e084b71b7a237447488a325021cd43a693c709c221fa7e5c6290d46195243ac02b2372170433485190a12177417a835d10ea12dc6e0c325234a517a404c2f506ba130419084b7101236f61e083c3241613741c248758982127c404c4e110ea2024314887f01f2)) (q (ReplayFast.packedGroup 6 0x532a534c45d0236532c3ac8765000e29a2882c115032543d62a18f00a1e30b3480e50cb840207fc6c450c5915a226a846c6af1e69422e2d6851ca0ff182c754507785b6309a82ac2c51d5140de324864f1f1d40b6093862923f93fe629a846b29e13fde7fb80fd01fe23c27fbc8ff01f2245a7f0c8970cd53ea616082c51ced3a2607581149c63092c1a282509c3b04442424e138b6e0a821a8c351047d378e89191ef19d9371e23d80e70b4621544464dc1827604dc0164dbf8f7e158a085c10b01e936f6191922291c721ac471423b847604ec9134d5f84c2064a5f8c1b917e207fc1008db099e30cfc891445588aa125a65cc6ad2429328607985bd17f1326629190f0976708342a18bb2986717dc9fa4bf19cee3f041038d5889770fdc1fa857309752fae17a92b326e652ca5e6c1250c5647f2006c52300191c262a38708978b27ac502836313b92f0638687bf185129a636b88d68de3039c1dc81ab01261bc227ec5a309f928fe28785e093f30df419849e5a73a11ba476d31f1119239622380ac919f00d402c81ed0101231604781ad00b22312465cbc901fa07e2462d27126cd22fe47b82f711f5214623d888d10a24be245dc251049608dc1c248af8102223e9938100911b11ec889471b8e3621ee36a88d69057016c415487787261ab431c88d490e722744694867859a520242ec01322992166022926c907f0c3c2e2883b8afe21ea419d3ad251520ae23d811b01ce125c3cb86b90f1a21722c4c589021a121240cd1152415187e2068f988a2f17d430f414ba1e61efc60482d10295142e3549526875b223c1668bc4870713741fc42a78afe1f7a0a9c19909a2054a012c383002e206405e8833117e007c1ae80250a1621ca012c383054e20cc40c8025002e02f413e8587003e0d7446788c50d52547496e9519080a2162012c517106600941fb801f0706005c40c827d0b0e0d744579155107622ea1c1c01f06fa0eb2153c01f06fe22fc00f82a7070621da153c017103202f4419827d117e161c00f835d054e21cc354951d25ba546440ec7550f1210148f14819917e20cc00f881d10320e0c41f4819911a219c41580170b0e20643a987d90afe519240cd29b103122fe0a183ac915f005c05e801f06ba142e28592dc906b12442d24833875a145c012801f07060df41fb8379106a232c45788ed10ce22fc41987550e9620ec41c88e491df10bc238406f80de4d5a475c0b1224923a635085c5061e194c90e91a291cf419c200907291c73aa415c8e7a91c319a42d893d123291626241928b0bf20a8212fc58904bd006626285850031237e350857f147d187634a868b0c39237626a84f103062c1246dd39908dd23662d8846b232515962d9853724620a7c00a81cd220d158e2b284f30ac5235e0198cb891ab1524a8f400f801e47e2469c00f250d15de007857691a3003cac748cd801e5592464c00f2b01231e00792a0827b003c09e47ed801e1fb245ac00f2a4104c600781309167003ca7a48ad801e54c2454c00f241d229e007925a80e7003c03948a5801e4e1a451c00f25a922860079278913f003c969489d801e45f20ecc00f03b1203e007880e902b003c40a489b801e452244cc00f226905ae007816a912f003c898410f801e043a088c00f022100b6007802c8a3b003c28e465986de4f1c90e8658912b13142c2857f0d4218a400c88070ca120be3a8874d0e721d0441748938f820fd49d89538912329a46e3488f9942398a446c37d003d1f2e3e583849117063434d48798a0e21e243ac6a110e9218e0d0886290671a8c4194737898a1cda443c6a31c25221602289f885930d74164488386de2faa26dc63709b5010e0218bc0910301d49aa413983425492041c139010510e62f8843890ff003c1298017238521f61c6917890f71a8c64c48798a1e49f243ac27d246d21be22f90c490db0d7ca73486986024a9a433c01710ce09e413e88be90cf52dc00b486583421b8437287270ea61fec33d886384f20e8a42fc6ad2469216e2008d9290b31d543c4924290af0c9446148538d164972427c2690d160614893484985563a22422c44308e5210e96383309077539426c868723c120e631584c507da47ea013c1a1004d20ce1b19518904f0c5ca944017802e208696d88210759208e1f6885690431a2c8f09467036206d415443ada936519a00bc3ad002d19be31b866e802f209c410801711220c344244821913e2084447862b002e22441b1889b0d5206c4419874f0fd2208c2bf82850ca60b3473a4833913e005c44892e30342208a410c1b7036a0de4645450b8152519a1d6c827054f0e0c00f4017834e005c074889e802f20cc44582a7002e0eb4447851b036e142c323862b104221b40d1837d11361a842bf86530ffa1d04147928f1fb60cec44b85e3024213740b34833909206dc0d98cc3112a20cc1908491113920ce0db81b310630bb417586892b25005e00b82a7875a223c1b283671062227a00fc1b1036a092200bc3ad111e06dc00f8017104221b4419889f0b8a227441182a706420c9444588490116221c147807906fa356a153c82110da17040db81b106fa0a9a419c82110634544436482f99e20b5a414c353030222d41aa43ad836e06d41d6882790da208607c88488cb7069427081648cb3196c33b8658903717546af48098896) (q (ReplayFast.packedGroup 6 0xae47ae55818dd254ba9dcc2c72b6d4cfe7358e6f267e398a6f3c5df2772455a6b1c3e72b02455c35a81a725321cd43e08d630495187e6f38ddf0c3e3e526f3cde7080e10246f54de79f76102c6f35581ab6a560494383e72b77092c3e08734ab7343b41c255b7856a3d7aac0d5b5158a0c9c1ca863f2b012b161f38735958a1cd2adac3e706624dec8cc430b86220c2c17c89ceab67399c0568f809acb1ac494583271ac953ee09494fb01f2285e485827d142d459e7fb828322cd56c6a7d89b4ab5f16cc2f15287a50e4792ad6c45d1ee156ae73282b51eb9415e35790569f933f2423b55a98bc6562ea1985ac8ae715bc2b9526d8722384c14e958b0541358e8d0885d0722011c93692bd06e6358a21ac4351a790a6614c82f2809301240b855a7895210f2a94c0412a51568e1668e6a98cf0b2c73b47f98ff2149c6335557aaae39caad0d58d272e43f29bdd3a526f5567690e8326ab2f197ca815593aa8a485aac7c22f07094d569aa8e66ab174984a19537b823a4deaac4c5750ae2468aac2c33f246156069c286b10c42540caa28326aacb0c2c18889eaaac34bbc8d15557859a3f02644cbc308163222aa8c6a10afe0cf2910c67f244148f61ca923ca4931a54a9e4fd59df655426dacfd51eca102c6da4ac5958a49246f54ac587fa2b1231fd44f07ee0fd431f91a28a1702f42854e0da89e1ecc34d4ac5880a377a505ce0d158a282aaa8cc6f2b0a2712a9ec85d234222d41025539846a00b2a99ca4314ce0d8c5275527aa4e3e5aa79d4f31ef6182c7bf5531aa6209dc1418946aa63262c13a8afcaa5300e46ef55279dca07bc7345525859a3e6aa90d1bf11512aa62488aa8a34300548d0551f88ee11d426a8442aa3b4eb42a893b6a9fb39f41588e9aa9f339cc15a8f68a563149495853b59d8a0ad47fd52db8a4e080497352b1a5620f1a3cac4510f29179e41085e6a5b318cc96c47ed803e1fb2470c46911c1237e26288de91df1374477486584f22192469d2db11a515de282857690f3144c43c489f9042227a40ac821102918ee2dd93b48477031c11d40838c76020aa7ac4a908ce14141fc80230a0e1102a78c089010e4416012802c8ab7071488245198a42156a152c2a5010909ee13d8518a5b31a3c96c46cb871a1b2a8eec6a523b9144613c8510a7d31a7c9f4467583f619d2453c1b7114d539e0ae815710b152469d29490a9af336c6764ef3856a3bcaa68ce69056a3d82139c27329a1530e23a847709ba110aa5bcc1f049552ce7cd82cd1cd1526e177942b021d4c5698a81b305d55256125833f047d424622684612121097e393878104be490c11283eb0af10cfe125833f04a152465578a93063626c218cc319062e27ea454d42b115122ae1bd91231155520618a8b3ca8cf0c3c1868a02a8b70904a2d546586f608fa62dc3fd20712efe62d840b177d4c662d995368277008c09d9318a8bf40647b7820d1ad9514e6b7840b1af550ee2029038a84b0c941c2521f833e0db4351921ea59b1a7c2e2861490db21b4966541f984e0872a06c111090d485690a8d0507fa343290ac40b07fe36928ddc0a1047d1fc68dd92150fe1502652594f8a7f707fc76853f9815a3dc2900d2010d354fd6a4a829ca76b0d0c14f53afa1ba07829d5c1e70659415e31b869a88a711942299056a5574b2c18292a0a33707140ef910580a6466a70bd1bf1c2d04f609e84b8814f0624053810e8147008c0519104a3170d6409b8e1306a944168c5910497d72fac95553a586220c2c18989f28917043424551fd8bfa47f29cec39303254e6600f800f0cd9220e4c789b9135a220c4d9538781da11d2694c50d07bd0b966948d1a822b0b9408a4f0180b601647804e0b880239b215fce0b080a0afa9bdc9ad061e26da9b3cf8b1a9207ec77153579cce3e2c1038d48a6ab0b347c7533b8bea0452993c5250a423e62991c11b1aa54c7e6ec84251ed54c568df82eea56746fc1794ac7a5660c5456352b3a566272a245c42b090910de98a843709154bc607e80ff13214b8e4ea8a131422017c4f1452f8a5e14cca488edaa3e70d6c31e91f2962f049c58b52d58b5a16d423a52a78d1e4a9a969c8ad0c354ace17e89baa54f15e48df52a18c864eba943c5370c414a162f981e4a32b006c8ca5281a39207924d0d3f91342280293ec5ad22c130ce3598c32a4f30c7c111525da1ba077292dd1490439494e8cd9542970b2e1415052478d560caa91ed1bf0d3548de1cb826b04da01a490b523580d2078a89ac01b2269489e74c82b91cf146e68dc8e96a43b1aacaa25217a336078a2c4d1150b11485623291baa41f03d40165135802244d2900d2470bfa14727f3c2b51fcd47fea6b8b50a3fb0f6c2a951fba64602028fcc97d12f6252c02f8956a3e7190428e51c3872e235489e4dff819e0002464ce071bfe10047014433919210ca180cb3b14020c04585509788ba117c22c9096a37f17fc2fd851c93a717ac4e9458d84a6005c2c6858b11a24e122b9c5730d3546e615a8fcea34b182c08d84e2a347185c30c869aa32b008c08a517d9c0a182c704517981ea21fa8b3d3f9134227fa8afc09d019545561d483ab030a48f28a8c11b1af545362a988968703153c1c0514b823635b28a4cc2707d14516355866ca26b007445a5131831606140b3512582ba055c0c951138ec6) (ReplayFast.packedGroup 6 0x2960528fd4a52735bc1fe8d728e8752f43a18912a493514c67e4fc785723f1a053c18f014d40f60c281649c074924701840908164122701ce07080e380a810d29119b605ba62dd18919b639fa1fdc3fb2042101c62d43fba05241241fd903c924310bc87642f985f22482943d0271ade081c747518f90be4cf22afd18f0abd40962e885d90a3933b67e48ceca04340942009020a4cf515405c5249a05240942068dfa86170c2c4794db59b6a3dc28fec2cd1af910ee2da843aa3cb0c644f45013847202e24d3d013080e406a185c9ad04f2269a11cc09b047215e2095c30b02552e065c081baa1e3007487851d58162343223ec42708fa568a8bac11d22e946ae1fd8fac868f0d1c2ba8644a343156c9d7514d815a404a11ec23d04e144d622e845f205543c600d814121b939568df82ec8fa701e40ce87d295071d843058e54924324844db82fd1351248618a8a82825704ac490454fa20643a424184850a9e4eca077c0ef06b142468788e8ca11f4f7c1514311854244549a942f986220c4c17c4b2b86ca0dc45955083856a3f4a250c4a1056a0b3479d4e158896420c2028e14805711640154cf18c3216b46784ef5a59656e2730ce612a662cfc1b48b1491b711ec46d4df5856a37d276ad12305913986a99836f06c22c8a4bbc97711fe12444bd4b71a68645325a1c48f16e12cde59b8b43091a12444f54b4393e6123c59e4b37968627b42498b3699e319148d1434185ba0d040c948e386c62c7a164c2c911c503260af81590325019e0648045011633c403386b3257a307a678c06719e24bec064804510ba3b5405c4cf18192217402280b907ce022c033806300c246846788e611dea3fac121950325220c9c2fb82f3285e479277ac0c910ba011405c806707ce02a44268ed5a9ce4b12730c0a9048e21346b2c15b02aa064a678c0c9008a46aa033c3e700cd22d634a92a683d7140c8ea406783d60cb4064804510ba019c34cd1850171019e033885d0192011405c953d0d161a64a7391e080cf4dec064885d03d60cb47bd88b51ede3dc406480450116019477080671ee656b48eb875b0d7222347bb911505623d7245acf711efa101c4428f7883d707ac0648045004a21748d0808b021e33c445a81eb1aca33c26f3c2a328664d2a678c33119e107ae0f580c9008a022c012885d021e46846f388b5916a307a706cf8f05723d7a45ac061008a068c95e92930d121a2c9cf88b50546144c283823f23ca09226f3c1eb1acb0324022808b06fa307a0f5c0c9008a022c032802510ba043c8d0839506624dec84782eb11523dc4151868f1aca307c064804501160194a7392911ef2090c23081eb1b6b02b47324d6586f2307a6b1d3df0059193e3278ed49abf47f444b4cf181920114045806500c6492417840c987ce03223f8c7f108c64242554c6b10d5a177a540c331064e1ac42fb861a924326a417b89ac90274f741608dc489432484730443dab1223420c8c24b0f8203c2064cd63019206448a38a88832303248a38191019218842ea92871ac60814128824b045e4b1c1c241918192451c0c892eb019221746b1820526f6092c11983f727b90646064914708ea111406491a11ac64dec4c4843d2b7e09441258cf1032110f66b184450192468442e802507ca506494582a10322011ca9e8695255106463f2934f2b823a12095c311150103266b1843d02562a248ab86b10322090402391ad01924af455441918322358c42e843d02562a248ab9299098246843588c0124da0e441f28d5f0c7e204c33492bd06e6092c6da8225025212846e282b508ba37c42128fe69abf181430d85f1232620343f28ebf269e1504ae08891007a4ac42c994829513195407e86ba832310f4358812b0c0a21740128d6307ca11e494585f5010a3594954861b03224a648ab802f008e18fc260881306fa0dcc1bf92cf049608946da8129094237140dd87130f3a03f424d44a19562287caa88a88888703e44da412b887a468442e80251ac60f94977844325d6379c600929908d25644a2285d50b9e186430b824b04a256241d2837311a21284ac6858d0c8a1eec0958d5e9bcf009410283270b1a55846f395bd11a1379e0ed87ba88874bbc21e91a1270a11dc23a86b109aa54ac96a8442955f092cac78250887b0cc421e8aaf1bcd32e61bf8250955f111421e92eb1ac60f94196928b0662468442e929909aa0fd4ac28dc5155e0804ae08ab50b263f9a557d3b5155e0ff41ff8e3c955f4ed484c84051c3110f69338d6307ca0cb419891a110ba009421e804723ca46b4045810f0a0e01840d39157151e4e9c89a8aa9a2ce53ea21ec32d25160cc41c881a725321ad4554880d087a464cad38cb90b6a50cca35841d1dea503a554c33107220cb44ff95c305be0b6c7068ef515522abaae1c7e5269e5704448840b29053b2676482b91d01570610080aca4cf358c1f2832d2516468442e92672b7f4794283951ea4cf0cb4945926708ee1114198839109da547c43c92d5286651ac6e28ef5015a1f926b1c85d1ac5568e2b983f2aa0316cc19f829ea85b4dac289942ca73b3f0415c8f68a5c3568c7d3526788ea11dc97084a924cd467607780eb273a0a7a7d4cfa91cca0b347bf4813a33a204c281850f2a02178aadec575049556de2b983f885f30be44eb4a8386220bec54155b59efe)))) (q (q (ReplayFast.packedGroup 6 0x844121826886a33e54849859321290286050888b0aea0d428a0d0c11c6a10348634f199e321144786486790ce404415a8eda8a5f14bc8a04a3f8a0628fa36fc6df0201588615c907a972f2e5cb10909b0a524262b10c5210a464272a4ac2cb1b654e567df8daf03e63c82841d0831d354df69ca8d20a55b4ab47be904d04023a5a258c4b11cfd47968f28405210d34a600d8d28857f0afc9be53fba7f6386471e84071c714fee9fd9099081243329fdc40d0816424a3e5d2cb0f9531d62918c749a3b34749fd4c51867e3144a4a55d7925e15fc4994a73951a29cc13e8922a0bf08dc1244fd3a0be0ae47e942e1804a043c17082f2a7cb07ec7e040c7872a568c1fa83f305c6031a4e9c5e913a50b961fe82e49d57575c9f24d8f9d5608340fa8d3290b7365c42d8d8e9a03365c6c784051a011f6e3ed8e690a4e3e5a215c023085650322c4d28b0b11580eb018d58abd737b415c8dd8a7734ee47334e13abd6384a25cc4bb0971587e8e1826eac3b33e40fd8dc8a6934d244cb5413a5860872940d41325014fee9fd8daaac37003c456958cac3306148e05413a8260f32b0bc55b03c957f60e8821aaa63067406a421981120862a0bc3e70445194634f8650a58715441f4520f8262483a8afcd8903e63c0a069c1a12586034a82bc1ff041a033c6e14657981a46f2208c4110cae1df440246ed8dda266a820c26122bd40b605590409057112c4154fed83ea3fb2810cc1f2a61316e3e0902092431f0462d45fd8bfa57f221ac4dd124108f61c89056818f031c11e410d821a10d22bbc8210aed10de28384368df3066437c44c9899240b2462c031118923a61b688e8a43f0c3490f53998d564e62960d2b704410ea61d594170751439e87392c0958f03cc2de961281df0a84077829e8fdb06943f64951958e2c3c13e8950ac2b12040c955fbabf63bc2337c6ad09ae19bab09c87f2c132274136509184fa255282ad09105820af482a5091a1220b1c1658e98a81f1a24a07560780ce2faa8a6c5c313113a368a68e8caa6750340889532a8e35824b03539fa73e51c2b08c2ed05d6583e3448ac0ac1b0f7c1f4560b83aa0bc2b04c2c5057a3e3aa69d4d3232d581e7b782cb1efd58169ef829cabfb0f6c24152038cfe480aa66d5fd299a295a767c45f08963b3ab01c2cd1a214d869b0826d226202e2b00c323043a098ca2e54c1850a5302affc11b19f157f626384d1169557ee1668e42a99b1314528539ba736533455e55f987c24a2a87bd0f71bd157de0e788a0abeb4b1c43655f39f063b8c7c388511ebd4bb61ca92ecabe300547a3cbf90a1e303276ec71f21e61fac7a38cb31db957be166905eabdb3e5c0568e72abd70e4c14e55e9811253c4af3c23114e154ce3449532abcb0ad47f25531804a31ec466543f842a019a78ed53114fe2af413e893290032004a1f429b902a0a6c538463d90520d6431e82a09d5736ac0f98f1c9c9339f47558e4910a23abaaf1c11b1a952d0e2498b4290a71234480481984d2214c13540cb90320a7a04ec43122f101ae04e806b019531565f88ed918aa348a9facb9b2a7e099c9fa53a9a7520eb2595c2db237910c640a843114e321fc1344a49965629c41b38a48abbf0a0caef55e183ea083469c4d1d841a080468e541f863e507aa61c90711f2017c4845387a70e530aaefca3504ea288aaeec6a50b35576e51280b1126157668cb94ab091a07e289ed13d04dd575e10682011a31575650088ff050a27aaae9cb7716a20a144c653a3a7461d0aae8c6b125a543160da81d104c64312ae7c21d0646309aae6ce691f2e081c6a54d63838a014c0da8261039e08c46b155cb816a572605b802cab8f0b6c5cd55c585624ee473155c388ba02b250cc35f14315046171832a85c343741709410a8e75474ae14257a8e650249cd828304ad570e40a850f276d1186230905eab7f36dc0568ddeab7b073410e45318a623022adcc1c325660caa8bcc2690316063c8bc48bd831606140b14299917a0a62ad3c21d066156662c6826aab1f4eb41f455618b1a41fe43f826c949739c47dc82071aa50a6640a8269031e0a6443f434f85ba0b7c1a7888b0325290683f8ea493b7276c1af836d13cd21b65208a4b10d9554688a84709d0f43a474391c48b1f163c34d553da9ae448a53bc5870b0a29daa99d40f090d020e041829c8b1f156c2c748e391c62db2a8dc963122e0d844ab54fb99b6398287ec4ab21f90d3e0c9834f211d539e5318a4f122e009c52c54bd821e0bca9bfc63726fd357e3488d5e86ab0d541a986872b31520ea9f9433053d4f4600e8c0c9647546c59f835f1645480634492008b73336ca4f835506a616e49e854458ab21662900c68f0d2a48029b1d49f19b6448a06bc0b101ad314e2c28c529d83527c9b191229d030b2c76c4e4b9c963a0475c88511d8150be23a91150591503e34786950d2e48028ced19d054147961ff840b21750c765718315137d0c6618c8b33063a47929d9c45107fa102c7144b0da7660c3c17b8b0ca7672c0417e8b3c8abf01642a1855ea75f183c3098e3e934f269c80b53a79ede35b40678df8a73f0b141558fdaa5f73b942378f909407280c18789eaa5ab293c59c84c9167d43d600e80cb27bd412e2a090f4a093412c828864d20914ac67c78f8d0c923e22953c57322413f5669b82551a85) (ReplayFast.packedGroup 6 0x479459583e70cae368a595c3351c5a4794762852d1d8a0f9c6d1811b227e3eaa32bd4eb07c242cc05590a0866b3f6c8438407216e332c63d9087008214ac22e83c70eb61c7c19a90b31656091c32b90670596412485e4b2ba10e3b149da82cd015a42f416081e728f640ec0338b2a8caf012c121824701723d44833808d0ad60d941164335a10e14ac020845d078e1d6c38f8c1f066a3b149da82cd058e02b485e90670582079c2348669188e40ec0338656866b012c121824701723d44833808d0ad608b419983351ff5332e7ed9087080e42dc295814302ae05740b09067058e3b1466582cb2179332e1219067209242cc2348ccaa0931e546d18feb057a40ea3cac11b0f29332e22e90670b6216e46658da3023627ac1af89dc999714dc66588591fd6084c81d8fab102a04748244fdba8be3b141f38da307c242847ed9393217a11ac41590b2a8bf517c1f38da29ff7448c7fd545f8a5a0f84850811b00b6517c9874fdb809a469c1e68ec50a6a3f6aa2fc1ff1f554e4e165824720cd3f6e16690bc886f144c21b401f803e3f6a942c1b52c9541060cf93928a371a5cb1a442b802a10aa219c51b086532be356928485bf1a5416f450f8646019a1bbc377195d01a603490408367078c28781b30a0658240ee541fa66e56e2894d601044515be2b79128a817507c1114e8783663a1a862c39721894fd6ae78222a3170e4c8c544378a3610da563c1b7158d4f7e41096129ecb3d94a93535f83ce577a5cfcb9f27e94d561ae95c48867143c219400f801e36e2958c4d52a454a1631b94c88c4717cc311525f8d62188c8e69284a44b463446b52119a1658dc0ff8dc2a417065c0cc819b11f5480619595bd066146ae9aa8a9d06d6289a09ec1b52596271409e51898bae18828b4c25128ca092a892d173274215e2888cc190952144c379844126be03b2870c20f0c26047c8c84df780b637da065c1e700cd020e88a80cb2416020a824c9eb138609e447f503d939a09e4484406d838a014c60f806900da4492748cc291d2110ce2fc8432a02f062c81e464da5621934b164c73880e46aa61cc42b0d1e1a542bc940e82971d6c0a5875c985b162c9084c1594a653044894ba7a58a0caa346c68d072a1a5c1c88c148ceb014c1c98395072e0e444a7867504aa30ec6168c390b260a3c58c8279174d19d61ca8391072e253c0299011051e2e346398c710a42164c33a501187260e5c1c88ad321c22b2a625d049203a405c324901a89f713ec27b820f1895403e234902a8e2f07ec38b8c08860b1624182500ba2c614dc120947307d13d867b082b91f353ffe236959a9feb45a409d45b7ac2a1a6a1a7c01f27be0a8c1a78dc124490d3e2db834e9fd307bc3fc4fdb9b8246227e8c0f928153db626589de85bf1a2416f8e128ee70fb48f1877323b93cee92f83028417517c10582091b113a2e8b993a12b2522d69008482814f029c45a82f09bef07fc8884835980a20d497f457b84a64b6a259cf6d201e3cec8088df709663a2c8078fd11fea2f042bd4fd187c237de2598e8b1eda403c7f483fd1ffe570420584071bee402c89c84a910193cee2c990109783149c1038bc1221d3bde2938bc1278135ae293820700b64c3a259c4b3048e5782259cfdb09660af47e844b3a8ce35ac80895e1201e14842598fe926523bda259d0110a565784a338d6b0966084477bcef71eda164c33a824304aa3cea259c04b2af214147b6820d0b26101c1fe900b1ffe026c60c9121017212cc26e8aacabc340442128df6a90312a46375467842e019a9aac37106da286a791d5e11e45319e9aa82c718cd5036108833082d749a42f0816b0b6250328f4c28523d204e2908c63524210c7618e830f061a272a501ca0328ce5202b25c89d28f107c634481f0ac9302dc1e65647a34e0942749ce9307fa3a5a74dc2c71d35591602c81ed261d2e062968b80a11728fc29b908aac8719cc3388a3f0a6e225ab20c50d0a0a49a47f05607865601cc198519d8436019a304c6090cd53a160f396068c1f3a14309860f1db10d3e1a7919ca7a3141c28193d117f158fe22e844b1d5d1dfe88a92cb0efd13f61dd84fc965f1f4c5975429a852330a99dd545267558f61f694398dc21e048f1542b87da478a9c9c281062e0e8a667c6a10afe54ba153c585054d2f663ef87550dce1e249c980d890c750e443142eda8560bb42d9851c979f333c5ec8bceac77092c741823507090b562a382d4a11b0dfc84653ed81da2ff246ec4d5084e2374278868f27d958e634d82df2a7d4c3e01a930e9a8b3da46a282071cc521a64a9896d131a21a448456379b6e33e41038de8ac6b43741c054b98f461f529cad4b91f3145be8b79394a2bf457c10681f51a5557be7e18ded08163e6aa28c69b05c6514274dd5ef1d352e162818507170944be08d8d1e8a931524897563388ce0f32b18c00d1cdd58be9a793878b26219a9a0c5f5268140de2c98daa822311dc8928111270d193632690371f8558b67dd864b1f7958ae26f8672ac53046c6804f2785723c9a16ac25500ba0b52294c5290a423f025b8c66b087e2dc20e5c543039533ee67d84251ad1589e34586910cd9589620e82cb057d588e33e8614ab9b14ec96952ed87223fac976534d8d5a19b290ad34d0c41425629a86192b12422a680d2151a01222e75595cc8aeb)) (q (ReplayFast.packedGroup 6 0x90428e924b0a1118f622294bf22c6079c3568671048e401c6ab8eef1f763ed46f5805901ce053c07b4625a97e52320d6c69126521a3c0d88539035a225c284c3e10aa506b600591630a72177419285e31ff21a4c348868f2512079c93b932903620f842a9843d102a06b412692c7284906b6222824702a201fe5e495f52785002e027807f02e2469c00582350362013c29c8237045e09040d6807f08ce54cc28495d1200d14267c682cb1f8511362d98ffe835b002c059c24122ad01fe0058241249e01fa049c46b283901fe049800b048232a429c92772652458c03f80b31ff205a40f381ad0a12033c7da8fbb089a0542284c11b11e106b66e98e371c760164073844d01ef00cc08d88ae816705a40f380b31c223e3478290790dba41f2059c2cb1c823f0c06791570e8501fe049800b048205a429c9277001609046c594950a7249dc6ab800b0482362c117916300fe0c949d1407fa8b20ac46b4400b812609341bc9329009e14e414d833324ee03dc04993290a720ccc8b181e724ee002c6a18d571a6e3f5468691810e421c6465983e11b3d002e049824d06f6458c0f39329009e00cc03f8dd71dbe3cbc06780b31eaa112c368811b1eb6002c0a781711ead02ce067916303ce3fe43688f5a80ff024c126837b06f24ca48b181e700fe37ac77780b31f6a3fe47e1810180b2235c305810081674ca47778059011e06b4019916303ce0eec073930a80ff458c0f38539009e14246e980cf016601fc1f08f1481670eec40f8f1b029e58cc78f407f811e06b403f86db0c4a235a03fc0330166053c78f94eb1e3651fc03f450980b21b7a07bcdaf1f7e3c847ac8e3d0066016406781ab04aa023c4868825230203dc93840938a7249dc9949163009e091c121829b1b3a14246d790791f7e3c847ac803300b206acabe90bb1b560ee40499321063e20a43919115279a1b0a284d3290a7249dc6ce8243048e458c0278509063e02e463d80970c791bc601980590a861bc20a8cd571f1a3bbc7dd8fb5006601640a8811b11ae039c447450985360ccc0f3957d0a12355c7978eef1f5a01648b2887b0e451426abe83330a1236ae9d18da3983e007a284cd8b1e8a3c1483485092361367629c8243048e59249488d5b8d0e446a377d57904991b7e38d91b08dbb033c368c0590c16552c080d18d1831002e005807d000a001c36f80b280171b4c36886ef0dba002c0804d1f8a9e547260cc1fb193104460ae809b0952306488886f30a2604423b9c2830ee5332e10890e8995332a40a8814d1c7532a6708814f20e9114e229907097e3046c6a44b598c163bb2595cd8d0572356a384c3b70e11239e1ed83e884bb161c12e48c58cee588a45cd3170ac11cf644b86708dd71aec8a6939a8b7b02ac8364545860a10342a283e121520f9c0b88d9d009e046c75d852d227e3e8a2a2c3050b7a15141f083e71b3915162a2840d07c242a485394eb059a3aea2dec3e1215d151607382cd05960eec1f08ebb20c209047d18f4f118a3c4c99482c520610c1687d85451c6a038c6e191a7088a013c18281711c7e039c2d1847b08461e3c3b4888d1ba20b149948e04860b15140718dc3234e0c1423991a68a8b038c6e191a7078a43bca75846b1c7238fc32483e7271a03cc2de8d0b023611ac71f804f03620b2c1629163054644547078e0504220c7c1bd8de910e640f44fa4335a9ea119c1e68013002a50b2182c46d08d645041f3882b1a1501ee19a83fd080a034470c807b01c714b40dc83e707c2342c712811b00b6484498740d1866a0ff40e480e300f614b4068909b007e0b1c15a82c120b63f9481382451e9616cc0b081b918f648c45fc83331eca22e20e4c0e3182601ec29680d107ce36c408d83e1215e016c5f8930e838f119c182417f9d0602e2071c33507fa100484984051c72013403d80e3079a14d416690ce81c701ec19a8401007e101471c83fd212606e422280d1219e11ac1f383e1218236ac85480e708f6046c02d8b5929260b0436686eb0b66411c46b81011c9a050c63d8bf881a30b3403dc335080a100403d8e391da2091c03d833508020ff48498ed107c242a41f38dab234e239c06890c108d60b2c86740d180b6469c22280e71b4501ee19a83fd16563acc19a83fd080a3864123905b00f60af4813407ba0b601ec6ca8feb199501ee17a82431e96024c0d6804b195a32a41dc80330236347c99a92e91e1a079c02c8f972642095439187210daa1b0c38c807b01c2038c07281c9038e0334068817f0a8a1cf268fd05b19970b2c84d4b2b866a10146658c131656347c1f38db10596091c6c44d1f87ce347a595c335165614e471683e11d7530f69a98c3c9c5b10146658c13165614e47168ecb08ce3b641e7830527e538b676c845f0066039c2d1934f058a3a5403a912f08f62d6421186cd0f1e16943b481e7111a4f447274b2b806601d42028ccb009a304c1e6963307c211145958ecb1db23aec897847b01ce168c02d8b5908464d3c16582c50d9a1e3c7528e950b4a1da40b081e7111a0f5c60f8e4f0a7a3032595c3e118262cac85782cb048e4182595c04d079a1114b198c1316564324165824720d9368e8b181e708f6235c5ac86cc9997370c8d383e729d60f842228d0b1c6a3894595c03301ce11ec08d8b590d9a195e98b85a4866b0cd4716840d216e) (q (ReplayFast.packedGroup 6 0x31860218e8a98bb010cb1c434180860d02621c04327d931060219450987f010c84a443d808610f261dc0432c090b8602182e0985f010c933458f8086163a5fac043290510ee021843a97db010c9534be98086468223ec04308f92f96021908e97b3010c8784bd5808656da064c04301912f3e02195889787010c6b24573808615ca5dfc0432b452ef6021958a8c7f010c31f4baf808649f25d1c04324a52e4e0219216971b010c8d14b89808649725bcc04321b901be021806e90b3010c42c48d5808623525b9c0432a7d2c160218e4494db010ca3649c580864d2a4cec04328a916b602185ac92bb010caa140ed808603b244dc0431135226602188988d37010c34d41938086064a213cb05084e53b2457d1930b6b010ca1985b4911f010c6f3802321e904e60d082850b0a02fc5ec813890f73e346ee840b1f0121560348248909b004c011873a8e87004c3a1482986f208bc4118248904b0c6ca454823842206fc0de829a903f0f2c0284817834a13848db92512b9205a23e7c5e70c411d0e01195e68e7757dc4694719808656a238bc55b04411bc66a58d53080e355a071c0e300f63efa071ce730de23e5c1f08fbf07ce355438b8a4b081a038c02695571aaa3e8c29a83cd08d620ac7d9471787c23e8c19a8fb3059a02ac7e08c1301c51bc67df80431ce613f40f3840b080e37a47dc806d013653dc3d982cd1f82019c5f5838123461a6c33182b51ed24f4499b45558aaa21b236fc22f17b913f60f3806703e507d602f8a6c83e71b7c0f981f5081645ba0fac1f30dbe46f40f384fd0de21c640fa871719ed1c6637881f309fa1b7c8de81e71a161c5e02592e908ca3c8a0f9c6df237a079c38b820d03e6458c78647178dbe46f40f3871703ea458c6964717a37a079c8b18d9489fb1b7c378871709fa457a38bc6df237a1c5c0fa824719ed1c5e8de82471a1513f637886df237a079c38b81f519ee012c121957922de4ba469285050b260ff42038f230ad653fc6978d8f0c9613f404d936b1a611c5e37886df237a079c685804b25d20b2c79146f18dbe46f40f39171041a07cc0258f210e2e441a36fd1bd03ce1b7c3788de92af23efc38bc505225a0342378c6df1f7e1bc40f391bd22c6102c8b546df8de246f40fd87190dbe1c5c6e4824705964d9a38bc6f103ce46f48b1916b03f61c5a38cc6f103ce46f48b1916b03f614dcabc961d0e2f102c77746f183ce46f46aa91631a961bc4025961d0816355a378c1e7237a458c6a591070a0a355c3788cf907fa44b46a746f1a37a079c6ab91630816352a36fcd5927ca3bc236ec1b52a711b6e10893d1220d1b460218cf10bbd1b0e9c586978f7a1a4e38f90f31fd91a36abc850522590a6e117829a8ceb2cfc2bf8b3a8c7b25f42bf89788b97131c4114555845e0d4c0c58f3a8a13150c38b439781a23b5a1cac043009a499a1c9c1cf14e10e4674194e304a10e1e29685271f7d0b4e61e8e2a855b3f444ff818d81fe263a0b6c53921a9037e2d180e708f61422029c48f16e5010e0218053038a05b406f83e7043a4bba06fc16d0da2037a0c3d20b12ba4d220b6c3870086013c0b8804322c6014c0e28b9304420f9c02140df82da037c5c98c4082db037c620816d0d262e241c983950d2e0e440c38c43055a4c1408d947713b5061e0b68043251205b4123804301be31048b18393030e06341ca8697055a4c140b2947728490ab60b691a7008505b65f4816d18ba267415a8c3e82db0b345f440df85ea1a32021c0df00862efc15640df808602a406f884d187e091c1588c428087010c054873b01be21340b686930ce905b602180a9109a037c1ca83970722091c4a785cb00a631dc1698c6280870e5c1c98043138a2f3c156404380a607141ca83910c7a05b4021821d064d010e31e855500a607d40218be504aa1b0c3de90f319660f945fa46c380a605b42aa81f50a860ab41ca839117460caa021c16d072a0e4419580530aaa150c15680430e1a1efc0fa8ba282db1b6c31e855500a607d43618c2f17862fb41f2825502d91b6e31e82f50da105b60b6805d18fd1b4602981c5233a1b0a31ec63d07220ab41ca83970a7e3222361c053038a0e5c1c88221040918f6156863d177a102c61d463d8c7a1a4e10b92ec8c7b155402982550a860ab429283b507260e541cb83912022253c147863d16f22ebc5c68c6d102d18f62aa82ad00a64da406780df0ce915561568ce90aaa02a406f82b118e118961b289548aab155464a45cb857a0ac46304555855a15540548ce88aab2f54123884c89fb1f3c3e887c90a46168c27e85550b95142642a92fc835b1974331855a80ff1624a9e400b80fe002c2e891a682a34a64195400b80fe002c2e791a6801706b40a8807f0b624a24005916303ce14e493b93290bbe11142848539265206c49ad941e835b4a2494c4151848e455c8d38243048e01fc2d892890016458c0f3853924ee4ca422285cf02a206b4436957d1b163c1483c906f1e8a1bc483441ad848e14e499481b12b3e507a03fd2890016458c0f3853924ee4ca40d68ff90bc6177422283250c4a091c1218151102a01fa312c539035a17748b183250bc611147fc92890016079c93b9329258e142643683851b164f0c7088151195248ba0d6d1a7035a4a2429c9277265206c423585d50c4a18f440a8577113a) (ReplayFast.packedGroup 6 0x2040f381fb17262f8a3d6d1a707c2044429a84e90f5a2fdc324882b15da046c22c8bff0eda300c3cd86690936181460b47ad87c21eb43b88aed1982046c293913f18991eb608880dd002a00441f086d72a8e3304324882b00b6046c22c8cd711ae233c670930911b212ac0f38c2509da57e45c9479d88b21922398d1a707c20f9c5d68b7f173a306c3b8871526022e2a2d0c8c70799116e60d8aed1759115627995870f2d047e5eb845b088a1e743b0879b0e622f4c08f8bc709d2151c22a85a117951e7608f8bc70082116c222879c8e63047c5e3804108b6111439881108f3b2f5c3ccc525078d1cc62348bd717a21af629291c72aa9047e22d8445023d168608d83e516f5116e22d8bc707ce469c1f08b7b19ea2f5c5dc8bcb040e306c08d85a088b7117408f8bc708b62dec1f28bcb17ae151e53c91d689a712d4276869a88b7047c5e384e90236125c3cd8761299614ac5ed411f87ce0f845bd8649179504462a3811f0222116c26991a7059a2ee2269c11f08b604442a3844507c22f2caae8bd688b7151c22f81110a8e116c1f391a707c2134c5d6955d1739134e32482cd17ed116e08884d308ce1af422d8111009a0f842a38c8d0f321f9c15c82cd0c161e6c3e18c192aba32f46628c2117ee31a497286db09f6320222dc5470d7a557422d811107ce2e7235ec11107c2330432483e717591926274811b0e622bb2269c4d300ea04442a383e10d79134e08883e70a8e0b2c1668b95048e2dfa22dc3e10223151c08884d308b655da269c4d308b7116c3ce854689a7151c6588111194e192427584e708ee2d546578b5a88b7044408f854709ce116c5e38cb1194e2e6432488b90802328c1f29021193e050c26987ad0d72115c1668c1d235a2fca45cc45b022222e222dc54708b604445618ba90222151c02083e5197a2a0c6704ac3880e33acab58546917355dc2a34795994615a41f745238136026456d41118a8e04441658c8f0222148c2a382cd048e2fca088c1110082151c22d936d0ec21e6c607854708b601043ca8bac889f13ac27484970f2e1e6c35c8761158504462a3845b0a4600940228041089e1e546758cd707fa333408890208a47047c2a38bc700821194291479d88ca13a4ab493788a471e545eb445789d613a49e9411f823e115c658803d0a8e2ed467544578a8e0f841f38cc519d62ec460d85410a46182c35c81750f7a22e4605411f8a8e13a408f83e107ce115c35e8af10c1612543cb86b918361014206879c95e313ac2748cc1175a016c1e9876d0f36303a35ec4eb09d21af43b68ba115e233025d0c4e90c16306c24a957519751af627486c10f36559c24a860b19ad115e222844908ae32ec5d28cd7234e182c0ba8bfe88af115c35e8ba9066a10145d046bd88ae111420284eb09d21af438586b92aa61e7665b833519791af635e8ce1221e469c60146bd866a53ac666910f17f5047e08f840b1959047e2a3811f007a2ed208fc54709d2047c5cc83e5193e306c305876d0f3655b208fc5470d7a047c8878bf28d7b13a4389879d2add047e08f8c2b193d047e2a38c3109d2182c35e8c7d023e126c3cf86d71bfe312235ec60b18621af40808c1c8d7b30c42a88071042207841298c5f186a09046248c8f019e1af262fd3710e421efc2b18593189130c61068c48985713e46244c0f89d2117caad4bdf87c232b25dac45b0f292bc61e9805b17592b6e61a957319452b0e99983d28f2b13a43ca4a83a6da29e68868c1a8f2b2a0c9b6454799e6151c3ca83e517691e562a383e1196a1e542058bde8f2b151c5618cd307c232d453c8c0f03621e52561c54707fa0f8465a454799922b6c35c87bd158630ac2a38cef18be0bfe29084fd05fd2b0e53c8c0f158646b45da4adb983633ba561c4eb09d2016c1e986b90f7a33bc2a08cbf18bd29e653c8bdf15862b6a53cca7918bd2bb627584e92aa529e65618cb507fa334c53c81ff2272101c67384a911ca3372573c1ff03752b0e53c80350a5a33bc1038c8519de13ac35c8c3107c2332253ccbb514f22f7c5618adb881632d2561ca7917be33bc1f08cc918be4c0438586b918350f662a084eb09d207bc02e81bb26620f6253cca7907ce32d253cc3fd19a6026c2038ce7110a0b1c64d4795880e339c025852b013602e41e2814302221e5466e4227853a089c14f4a318342545a4e1d2c32c191b469dd86d085530aa4125493d8996521a264c19909911896312891284e72b0c4e18889146209cc35992bd127928c64448a3103f122264e1888914f20c3456d4a79911228c4ab28a789463508c56148899386222457891e7127b03e451848899a4a2b6c573893d017e069c4e18ac315da1a842bf952f0fba4abc373888914f134965738aed027224f2577d0d507d12b0e4e18ac315b62bb4577893d063604e45734acf86f618e486b867095872bb44e1893d15de069c35a914715ce1f4c53c83af063e2b0c074837315e2017c5674d0b87d647ba678c30d05ee2742674cdad206e354a659c69b0c6e2efa654c6a1257132565bc8b9299134c4c5b5473d83aa074c44b8c408aa7492c2a9873c98ff37bc7008dfd10a2372a63bd22718e30b3415a84b28677447419d812514c131b616d863a8087010c8884111808604421a7c043069d16de02185b68147010c0514c638086422a45ac0431169)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f866b78d7b28a64f5a0d6c1ad188d06ce0d984fc8f7351ac0bd47b7848209a23cec56f0e69018e894824880c3307c03180608f2b56442d893e68ef744dc25d47779fa2263c07f89b08eeb0fa429a8aee8edb1a9c518476b84224eb2172c2e5294d1d9e9bd83fa8e9336ec15a8df08e3715dca904703867e0e12380c409075a534427b8245080e02b48f98bdd1ce11bfe08d930e8db33a4c7474413823a4542030c06117850f5e2e985cd113a4872061c58507da104c8fa80c307ad1996a6094ce8c4b0d74342866528c60a0c14086248d0b081411782488ccb199450d8365150919961b58a188c130accad345ff8d5a4862178c023052a08fa0e5c1b7039622aa151c5e10bee0c8c90a41b78b660dec151801501ba16cc1bd82a3004619a4aa4829f0cca197c0db82f12a8a1784b2085370c1245a444980f085e316cc1bd82a3004619a4aa4860926b203c20e5c5b306f60a7c8919103054600740e5844f0bfe0f7c17485350cca197caa281b7247a31742bb82e922460dfc1f3822126f6081432441cb8b660dec151801501ba19a430485350b660dec15181b72a92008c9ac85d5113a19944478195053e448c881801d290a0b4407583e725320bc498e833103ce072c34286d90dfe101486180ab21551bfe85880ab213d1b666d684051b411a1634286d3880610346d246858d0a100c20680ab21451a16201840d2169072e34281cb1a06236c68341cba9461c6c0e5846f1c491a1667b8dcf10563732178d103290a160c34a82f1038a52ec0bd86848d97410c819882b1af51af64d1830f132d1a16a9d8649063a531c05e87fb0e521b9c06c8403081a3eb2324cd471eee20ac7b9460986f616cc8f394988a8f02f4518452381ba005436c401784a6005c44e44f79ed60ad473a400380061b2a279c0030e9113ae001887c89d3000c7e644e780061ee2255c0030e01126e001870288c7000c37f446180061a1222dc0030fc5115e00187e088ab000c3db444f8cca197c34d4421844608745c69410883f00fc0208e6888134d549dc43ff91aa0fa21eccec3058e0f0a1e9d26922410f46355860882974714b0f411f8a86052a088c3ad05b63ea2045c46308c101f61928222807b111c7c34003807a0444274811f00821174001807d01160f445d68c070236012c99a84fd092e30943cf805917550f46045807d007a301c6438247057a325a045c07d00062eb408f845d0236022a03ec003023e1174020879900fa1d6c08d811d17220f445bf95c117150f4601e811100964cd41218b8317162e1c3498bb080fb047c22e804109d248a43cc400387ca000c08f845d07a22fdc03e8cc087a3000c1e98b9d023e1174020811109d23fac640811d07a10f4e001811f08ba0104274811b07a3125c3cd8761078e14ac662411f800600f4088811f193e01341f380dd173a11ac255411f87c200f408884eb09ce0f945ef8b990066046c08f85050a6e32c45f98207221e1c2c38987670daa020489680050f29047e1f083e51732558c652811b17be00f427483d10a46047c65191390952329c22c84970f3e1c548878bf30096091caca80b887a30444ab18ca50b62046c27487770f36125c24d844507a1047e6589573186a047c0889563194a16c408d84eb09ce13a42b4840107de329c002846911ae1b4c3cd849b07a318142f0411f807a081c1218bf2811713a49148bb680fb5704626400380fa000c22e86490a8e2eb203ec003022213ac274845d0a8e01f46038feb190e047424b8455089d01f6001845d0a8e14cc5db844f0eb6047435c8c8708ae50fc612400380fa000c01e8111194a32b460d876b0eea148c04584690086328cab98c35023e2e644428243191e0b1c5f9411f80fa32b460d87710dae016c61888d6811701f4653808b0f3a2e62045c07d195a306c3b6879b0116307408884e908b2125c08e8c7d1fd62fcc293803f07b1022e01e804509d2019422c8497023a022c10a8c7c80fb0f9c0888535000600f486a844508d619245d240038896000caaa878f0ed201f4aaa878f0ed20f9c22d407d983632b2001c4eb09ce13a4223807d0842107c00184f680fb13ac274878f0d821da43b083d107a613cc999403d87fe22e435e811f00fa00f427584e709d2111c2048421083e13de00384f70ef60f4a204c07d11721af41ff8447023e00f427584e90f1e1b043b4876119aa0f421ffc8b90d7a04441ff840909de1f9c03e845d0a8e335a45cc11107fe102427787e700fa047c45c840b19b122e61f2807d023e558c2058bb08d7b04441ff840909de1f9c08f807d007a32ec22e86bd19811f9e25486f318850ffe03e811f07fe102c668414d91ba1a240a644278906583c242440980fa047c205840919c90536343842680fb047c03e814d09d6139c8f38cb102ca2d742bf8b5e829b13ac273814d14b62974658840d0afe329c26b8a5e829b0444275814f029a02c46538c8f12e619a4abf897482cb136409a81a502c91eb626c83f48e6322d4ac886c880fb04441f383e100fa11142358731173a2e94aaf845a8e631924255d563197501f61f391a719ea469c1f0811f0e621eb4255807d058e324a03ecaed0ee21b5c02d811b11ae01f482b820718ad12ae08880dd002a00448d383e1180e2fdc324882b15da016c08d845917fe1dc4601930911b21b5c27684ab2bf2) (ReplayFast.packedGroup 6 0x15cc007410988f202fc9218417082a19ec34183cf073e28c4945875104fe2c2c39c93f105b204145004069a26e0694aca913902c500b623e8479088a04241ed83e1005a01a43029523258e175c2e785f5004a11a428e848707ca440c61e81891ace10f439294c5064a43a496784fd092a1e7c38a87970f1a01ac9e0921b1d5e4be473e406982120534034816f1cfe4ec437985b7032613b423f887c80d304241f283e100d204dc08d811d2526104a09bc06902120f8401683e500d64b3c0a68479088a125c3cb879f0f361e3438a87610f860f1c09b846914f20b04761413780d204dc08483e1005a0f9403592cf08f211140a081bb05824a1a0a0c6d9072e3abc68c84fb279d01a609b810907ca0f84016806b00d24b3c23e8479088a050435a9299223611a463d910328f60b0c24b879f0f361c543b083c7065a420c0f394d106e64f0497183970b263ad2161c11b05863464181c2b51ab90b0e9be93ab0159050608483e507c200b403592cf08f2111419583312206079c2348ec30282046c056885a8283125c5c7879e826f04241f2802d07c201ac9678479088a37146809629092e1e7c38a8ae70e6901a61ae915700d101ae020803f272101a6034832b026d01a61ae810907ba009440b814d00d2062c881846925320094300842b06ba00b423e82491d060d2c0a08f3b27461022034d10308d213c494c811306ba04241f2802d08fa064c124806b00d213f491595bd281104de1ae8109005a0f8409b811322064f2c23482c310aa064a161c35d029a39fc1ec413786ba456c08483e1026e1384161413786ba456c08483e1026e11a4161c14d150504de1ae915b02120f9401683e108fa0534222887d09da0b0c3478695090239fc09b886d0386384c87287e106061b6444093a327f104de09b886c8903042416184810d2a1a3c43e84ed06ba456c1f0847d029a064c379848b18f61212245c35d10da384c1ab42c390fa13b41ae915b02120f94012802d07c211f40a68bbf090e10ac436818909161a443208e1321ca1f8440582c3023622049d182231105122ea3d8356805b11f429b81b102120f841ed802d0d6a4a648a3915708d2091c1f29103199613f4245916128422ef40c787b68917451c35a814d0b9e17d4a11843d177e2054b1495b10e6900b623e81b102120f841ed802d0916548c96385cf11a211a41c28d3d187a1e4a245c24708fa0534a2c9161038650842d7941507e60624195945b090a4d6a016c537036204241f083db0b8211f40a6802d2a461ac496385cf0bea23442608469177e440c61e8d67087a332c40a86bf10da120c4008bc901f230543328b251221120e7c28f8107fa3e32016c47d029a00b40e183f2805b11f4a2c8537036204241f083db07ba120c121804b187200b404b899d23e6044c23f832b14be43944369014890704241f0848308d2440c195848588d2440c885448382120f8407844278f5e39fc1fa93b12606064a084c48509061a54347842709da11b427095910212063c0c4928b2832122c23e814d088a162456185dd22c2070c28f83f310b20bd456dd14721c9216642c8adb1746019c0f394f1011a2bb49968dc5056a02b47f384250e912bb657694d11c920ad49e08ef31fce3ccc7f286930e152bb602080ad078e1d6c3c6933f1c960ff472f8ebd068a394242cc32b27ba4cb442c94e30276079c43683851d192b6e8a3925900cd12260cb8199298623da242d28b029a11ac23492992a462a0a084c485091211a40844ac388da0fa252fc4e110fb109c1f084708f2706243c9470180ea0fa223ec4df14be11c48e08183236a21f401285d9112e17fc0e585d50302510435691e7029a1114541928b0c024424179915908fa1a6c198821101e205ec0f38700950743941958a799c0644e41fd4a5fa382060c8da887d09be0f84235842690fb009426f86ad10fa4faa0a6c4d50299296e2fb93a124e928661668d38941302c496e48ed8d4e1a8c5bb405d80ba23b446b49d788be371a1a0c34117c9042e16d810a93a701ec86643438d360d0c4e24997835645fa4b9d59d0661237601c803319fd233e7c18d4910563e1a463c04d02fd22760368c0c8ee3011402382508caf26e42bf89b48adb274c4eb85ef1411036e05e80db23b6490a2b2c59300f50ece305807b2545071e0e383e71af9071e1f0904f206a046c0e38d6b1d31071e1f0903500b6071c82783b311ae1b3435c84f525fe411423c8565203a51d403f87c11bc515961238e091efe13e482843b3841a3dfa0e3c3e707c2413c6be90350066046c0e38e9929d6411427a87710dae195a0e3d03500b606e410388d70d9a31dc35c84f5038e41121a4c7431df50d162b682d483e70ecc27a41e38d060b620eec617089e17342e9889c82b3079c03381f303ce1acc2b288c70642069c94c915702b243a4012806707d207749cb923503c6064c064839500220074a35907f068a459c26a8bd883bb140c28695d108da06b20acc1df171207748cd850d069246ec0ac94b6918f15940f3806726e515960f3916300ce13f44638565186647622b2d16300ce49842b2912b23b1231e8b180672b1d22e645c82c123f922e69ae8d1491570c545994885aa8226e418d8a9c8cc71974331869a895749ac255487d87923f823f3cf9918ca3e4a3f1c44b08ba3642080c1fb0201)) (q (ReplayFast.packedGroup 6 0x12de29b9578893f445489193cb29ad110e93b850f0a064c921b1c4b718e61f9a094c9b5025203f45564129834624bc09492991532110c51191e7258e446c55e8a0b0f221a1c2668aa3093e0fb44318a7d288e224c546903906c627e4832412989c204a2332cc150cca50f213cd0e315a609e44ad403d807a3e023fcc24722ad1cce0338217228d1c6e91182310e3516263998edb235a3c941f3909d0b120104033821720a20b64869473387ce434c84e85892b823f0a36dd2a30c420a4a292c11d229506367e8818c8053503ca99802908521492182c3051c7917e636d80112be116662628fca88830c8c8e644138bf24e7a076c0ed08810b3e09284aa83c7451c0b9c4130642069c957806713420bd48ab837306ba536c7fb817313fe046c7e8828301f2299c2bf8d5682e7117c07f80fd132a264c4d2898f1eda0a3c2bf86a10506200c3fe88050e661ce43a087d9059e4afc2cc859b03de05cc0f144139342451c17a915706e60d74a6d87f901fe03f44ca89a51346017c20989930ab20c7c4c747f985ea27fc07c93ef14ce290c209805f0ab228ec18f8fd08fc3066405880d087134bc413941a38292479c0a484c1277e068c2658933034a2af4a918a9d052622141c441a3a77e05240d184c1152624a49629491155a04e454f41a389824a640d184c502924b1c2668a97029a0a4c3efc9ad09222a52266c4cd258e0a4c3f087f90fbe24b40a693f68fbf067c2bf92c705260a143ef47f98afe23cc32a87f583421f7e474867f0fbd1f8655b814d15691336963937a8347052449992c7052646a454e888507122af20b3c1a3026a059a1c4c139154d052626087e102921304268893301624a648d58a9d12662a9c87f8abc82931fd426384cd0ff226cc5558197288211f455b8a97156624b41428389020e2a8405880bf21fe052427447f981f226c44799441016226d44d6885f135e0d7487f47f589821f864c79299143a242c50d8a23061a04e23e1ca1d0f770c6c09c47b7883a0b149ee41b383ce06ca3dac4d1278e0dbc93247afa9be08341008d208f532c6c9ff8b508f3f45641954797856238322fec5fd1fae1e4e16584b28bfb0ac4b1045b5a3fe0bdc1878b128abb1ef42ae451b8d5616d21eec51b0bf90d961b283dc872700441c945f9857a51d221bc5f9086d13ee02084fa8f231aa4476452388d6148a097c1a5025d1e1601a8ae68e8b072c99b45bb833e2092049c535012510ae3549040805300a421544338a0e10ca1a9d291026616ec1a947259fd6402a170c2e1293506c60d896428e1306c4631462da6761a6a063d3b1018d17f6ad08be88147027c05141b5836a30fa292c82110e510f60da843c8687281c14289ec85d3384c1748342868b38f418293fa85270a4c547834512622a6c2928abb157e15fc0138aa4868b0d14292d1e7144a2a6c1b58a9b23ce2aec49895db21fe2a92273d22129b10d1654d836d157d0a4e4db80f9144909664158dfc8393005ca5d4177861a0c3c50a40d18afe32a204cd02100ce05dc04c81e701a2570c84c4099a9c60f8c04c808d03ce072410a825883930724826425984b2034485690bb1eb20d14790425983923efa0bbc17707ce019c12c82150181096603383e702ee538c1f280990a4e079c0dc81a9083e06ec385871f0d7243ccae18f931dca3e646228f291f221e4497d8edd22ca1fe4384888d059a17ac12c8611052618b43da84e682ef538c04c83e700ce05dc10a852703ce0f949e0870b0e1a1efc29287a90bfa150c12a82ff1e9917f67878f090a820bfa292c7a91dba422478586931e9105dea7180970132023460f83e70a4e019c1fd83e502ee451c2fe41779e82079c129852527823cfc0bb870a8bfb06e410d925f179206e410d9007232e13bc94584930c162574ae081f9201e17f236cc469261114960dc902908ba4ab405642d98a4a0b6235fc1a1033a27c233ec9a3061a295233dd15d07fd16de4918a85050a2a322dac5d32c35162622e845f2139108e2d1844908f6108a298d1e7277513ee01f80391b7512562fb88a8888316d422040eda7fa03b2245c3f31a520fd2242cfc72055120669080ad1b2d11fe0068de0882b26e44d4898f1356134414790e713bd104e2bf86a10b8a10543fa85970cfa104a20ac5c50d0619fca8a92cc8827454c32943dd824a4a321edc1112bf50f669d087ba87373f1416082ab1cf506de2d981b70bc50d2e4498c22860314c43ff42d996fa49bc3cc42c3ac5e0eb2097c4e1025d05be00c880711bd058e461915512a105068a39006826f3fdc9a382851341042600b826c801f280459d800f05ea0c0418d91cd16d5003e5ab8979017e0fac0d0813702822d94084800f14c61d443aa91e70e721e245008b6d2486105c20a86a30d060f3c413928b27e248fc585413786ba04dc53191e718b6238a0a0c39916ae25e405f87c107d605043a887550e721e2420b867b0b06058c9219209111202a40588a6302ca224a0b1c6bb03f209ac0e281cd25762c2a0a0c97903420e645ab80bf0f820fac3f9839b29160e7c5b686bb03f22dac33d88931b7a105c26b8acf16161e143a28b1e821304dc4bc81990162042209bc35d06de0d845b68921163d04265ab897907d6003c3aa87890211003e1cc80250fe60e6ca45839f16da07e45b5869d112617d4459958d09ae) (ReplayFast.packedGroup 6 0x164c094471b80ce091c0a487af080e1004755957d00f608341008d1a85870b0c0944025804a1c6a41cc02510712a8e012920e905f00944174859804a2162197c025065d00a6012802895430094ae641dd804a07721ebc02507ad2a6e01295ca8b4300942d04553804a154a54cc02516e11cc601287308e7b009439e4817804a205a546c02525652a0e0128dc082d700940b54a7d804a52f2053c025014d146e012851a94cf009472a4a63804a507a52fc0251abd292e012940e94830094ae84a23804a40924fbc0251c3925de012923c91a300948df48cd804a4b4a152c0250549232601288d0918300944664131804a04c2459c025116522b601288ac9157009495448a5804a2292451c025114522660128898912f009444b410f804a043a28ec0250a39227607c8a6690ab0c344554853933203fc4fb4053918228540298b6e8d932cdc007813916a627da060d147068603041f383e10a461922060c0c123310d0e59b86c32bb20a140078b430686123427140c19efa3dc40608407227244b47bc84d70d911b0e4bb88550d852126464840d28751b0e42988fe8d2746e416088488d1b199407f81f88bdb091ca3845bd87ce3b8c7c58f6f1f02117402082d887f30fe4078455d841609541f3905d1d4e1174ae08f8c8417362c12a85210b7a35fc1058cff1a92164c2ae8d1704024c0438687bf07c230a46c0455d8b7a35fc1058cff04aa10348d38d8707c211b4233855c8b7b082c67f840b1b15082e12a820b1a2e352410085bd2b8635fa2dec5bd1b0e082c3468d168b7b362c12a8d490b26082c68b82010b7a35fc1f08ef71b0116f62038d8a8417362c1058d8304aa0ff42008d7f1b0e53ac1f08c130abb36146c0800d1b19082e2ae8d6d0096082c12a809b1a921a642c993808abb15741218d408abb157469585bd1b1609543618d488abb084499482431afe17b46a0420b8c0a082c44e8d49048635042ae81e722c617b46bf455d9b1609542c985210252084469585430d26157244ecd1704aa362c29086051a9208042c993c11b7e1c32105c621113a345c6c5804b1ada09541218d491186164c10581290442288c60993a10a4a4d845e44a239a9209542c98d7f07fa101c6c18d87013602e42708a22913b0b046b646f3aa3e464a346cc13059a36322dec5bd03ce458c6c58d7f0bda3504121840b19fd17b66c58225049a0ff43468d828b7b095468b82011a91169e309849c88cb149c2908ea6870733c44f582fb16010b5e08285ed08aa169c16b40df9d4e094412a852107c23a7406f8ea308021eb474f40df84aa15041f38d1718263aa41c1844508ce037c750438398262904754825507ce345c86a850320aa00cc08d8101057246447238e7b03ce227212ad07904aa0e0c83c807b08ca0f9c6c4825507c2418419a85bc88cb0954232907884ab383c37982550f5b01a4abe425584aa383a379c07b20f1119620690728707102c82d4255a0b641e4203807b0152095483d838320320b042328ea484ab09541668ea487073e2c83c840720e601ec04d80410f6653dc2958827171a41b422883c70eca1c5437991e707051bcea7180b91b12012c3c28ea48707177c0e1838288cb41cc04d804b0f5a02e212ace0f20f23e2c1218f4308ca012c2e0807b080e026c83980b902ba1ecc94882c50bfa40642fc83491e06095413984dd07f21bcc2898be494774dec09591732a89038602b80e10d6d28b629a87448e1349a438445f9842217e22bec0b124c502be057857d23210e6e058867c857b0e6c15e82c7056239e2512c5b30b9a516a511c9a1189e2c0c0e688ca846b3144125823518d5281e0c285e6940308bc7f8944693db32ac1bf914f049a0614124826d00964cd498d471b837a06fc0e6871a936f26fc07c8a2c936b425c35d49b191d226be1b69202935315fc5a8484b9cda081c6a747af8f5e4ad2148c291109512d625a84b107ea4ec437981930036008c31649a580f64f224c9d4b51cd1260608d8d5692f315fc273495d88ba578a38ec5210e3a2e024adc22305251b0e2c985210d8524c61628fc0925f21b414d93a292475164600930692430c3c4fd48ed86da26e2471c45d08be3ada45ac2c52b6922a68d68e2e9137377c70c85931c3522265dd9353053909e613c8acb212209e458c484990923a5a442c44b08be4112441c22f254121f623a81e290e73f4c15887928ddf1bbc1244863918e094242dc2c70596348a427c7452a9e4cda35ec84f04d519f635e83150cf921662f092690b6222d2429c853120d20be99b81c3105d2156247849313010c6618c8a9086af177443685af06ad20e62e68017113520be72a90e4833706840cd891a905302fc2c2913323e9209e234804286c327ac4ee836113351ed61bd924e8cf356048a141e3989e078a007ca01001e03e4531400f9402479c33c8c89151e2cec5b6929b0e9e1fa41b6859916d2136494b8687001e47da33cca8f1676479c5b6929b0eaa1e243a5867902521ac494b8b6916ae491441c8273163e20a48b994468cf303e45318979062e09fc0d091e716da1a8c1d187550dce2d5c13f81a100f2450a33bc0b10f6903ee092830d03360dac082828f105e0e7c33b867901f60d92412c0f31389208601182de865f385c197480ba3960fda401cd1d14951f9e1b1912d0c3d133622e84591f29))) (q (q (ReplayFast.packedGroup 6 0x33410e837f0646182417180d1022253dc22740d186c619a41d640cd85ea408404c89931ce901de017837f183e31ec1238149019a515c1bf8045043a48044e181dd2681011610a95e8805f00bc1238077008a052410e80d106e60c7c19283a5019a09141f4940b0aa24edc0bc8c7b053a1f92017c2450292033403b804501a20c94123821d074a00bc0f383e92816154412993b702f211e4967839908ba486c05683c70eca1d84397879b050e125c897811b0c16164c6d940d180ee01140668149048e034460f89c30439034603b8045019a05241238245070a087463d80d106461ac4ab8914926724a8407084f1140e04da070c5f509ca11a42f3818f090d03469f0945680ef052412382450172025404b807706e60344070821502062134ade92010d223fd4ab8410386e6515a068c07706e602e404a824501a20386134945681a3052410a80cd183e270a03bc0b9029201dc1c283a5063e46544ce40778292509405c80e100ee177c1c283a5005901de17a8099019a00fc0a49425012a02340f38247048a0d74054852f03761c2c387871f0e5a0e141cc83a5063e267461d810300ee03440cd929881a3063424480d0831b06a413e8a39031a28dc02f8a288353247c48e81b300be243a068c1a90366034407c89088367257c2bf8866835309f40c680d101f227320c6c229094101de297803f035202340f380a905164b9c1c780bd024606342448076831b13040c64123947a29bc0fa8a4680ef12ac09281231162278c35b80771921066e426819b0d2a1a442df8433085213920cdc53b113d063623b9097001d03861c280b90136091c06683a502920c7c04a8c3b284a03840bcc02d0bbd038676487e507fa219a066c149048e091460f835d0672013404a818d074a0e9c1bf8373063e0c944ce8c3b232a0384066817b02f20f9c10e4179984e079462085030b424572066c325063e0ce4046804d2afa079c63d80a904a621343a18583038a0854066932f270e2682070c149031a0c7c1b98339012a0e9461d957d048e01ec8068396819b0334070852727821c2c38f81790fd60b3415a90bf28f63ff20bcc2cd056a3d6ca3d8f3881c3348472f8ec7023600cc3f587230daa16941f08ebc819b0bd4066910101c210040bc822b1cba0f840b884671cae53540068e5a82f314842c987230e421c7c36287bf0e561f2414382890b02066c3f987550f1205e405f937528fa10620bcc19b14ba0fbc093867681c3346c72c811b006608ac39186d50b4a0f8475c40cd8a42164c17a803f27824b6c385870f03361c7c3968289019a4dbc16682b51ea651ec79b40cd8a424f04385803f0b260ee42b48b810fe61a8c3a887550e721e2406693752a222d8458481792549033601f81a917820384066841916c24a94584418d98f6091c0a4833928ae179442682450d2a06343a18215240106360269561265e186a0a4c18d00ce091c1228149045a0cbc62a81b306a20fa20d9c4fd0f5e307cabe833900f60254106820103660b6c15c8d1286a3091c033818d048a0524116832f09fa44ec9d4432f89fa304c44583e908ba347c234941b03c61aea0c6c18d06a208b40a48245065e0dfc3308667040a23549db934106610cbe094835100ce091c63d8c1f065e0e941d383730586448c4e2829d22060b741ca8e2a865f08b41238245273608142bf886722764e3c134826b0aee0ce40c793850a760cba0c6c22d06a205241228c7b0cd21204102833109de12b4958818d0d7512b636c84e51a3e5662240c373029208b40338c130252091c967866906a213041ae80a9095a3c749d68a7314ee15fc350862b13be01ac208880508ba1f641e380ad0902165c5d98e50895b0524609806706e60e9c1d2866906a2091460f84ad03c6506a256c46909aa00b468f867b1c5644f21a8c14900ce0d4460983e886a30d44540824718f60e941d3839505860b74936435180ce0fa2116c0670c5a0fa41a8822d070e091c316841f03761c4c3b1814900ce091463d8c1f13a60e042a893ad272e1c6c68f8469261212b427684ef21f9274e1c395c31a963b94af196448e3752a45db95248de30b346ac462d86720524026817106a2091c63d8c1f09de13b44ce82cf06620dcc16182dd05390b3e9c295030c5908b612380671a2200cc1228e5306a205240548e73045a01340b88e770236040415c81451c86398c89d8e6a845b3444734845d1cd239d473985210ad62f9c260835d0ffe00163b286d70eb61c7c08d8a6911ae0004002805500ae0664167822c86a305240338247048a31ec60f83511cea34443788e7718261f6c27e8e691e8e532c22e875b0f1a0ff47368bfd1a3e4cfa378c24706a231ec60f84fd05723d1c731435198f6091c03386f106a2580a378c4fd26720cce15a8d448293019c1238c7b06660524378957d0e36200c103807b0f5d200ea878d568e3739d47058e708de3200c3788e75080e39a2378c6f106a3081caab84fd267253e20a4c1490666019c1238c7b183e39c47dd8d530a5a0ad408d8f671e8e591477543338e36019c123824510060ccc96783511da62a947684351807e06ec389876313a604a4a65835093a7570c6c9433380ce200cabe89d3155a0ccc67481288667149c3c2870b0e3e43cc55290b91eae0ad43f591652362402412983332b8e3c7a556ced3154b) (ReplayFast.packedGroup 6 0x8b403081ad096e04340f1c24900ce01b20d6c10d005e08b403090010d7611d40d68243009631ecab041ad8d0a3b520a4c4771369043611683210d664984033802f07d243a42bb814b0c2e06b40a4869b0b5a09ac79a908d0c8a0904122810d00a2234a0a4c22d0d66019c01783e9064243a40a5857702b204a462786910a360fa4874874324c2455c77d835d082a0524b1441ad835a16340f141ad805e019c1f4822d0d660c84874814b0c2e15dc930869b0b5a44f4137908d0c8a311c0c292b08297186ca8193850bea052a017c22d047e0c840d691630bee095c35d9477155e00bc4634257845a08fc19080fd0ca906b60d6822d047e0c8432a92c72bf21aec24781ec835b08b411f83210caa04a40d692c70d76123cafc8264835b06b4116823f0642458c557916300c2231a0d6c129045a08fc190865523ce03e40d6423f84ae08fa132ca95050a24aa12bc1590d6649841169163034e455c94c8061049607d4161846d03c508fe193822c847b046c32a422d8c4245cc11e85d7045908f6544823d0d66449c0c293a11802400a11ed17300ce18841f48535045b4e8435891cd1fbe48dc11988ac845706b4094422984ae0e14036c1b300d9086614e829f003a320a0facc3b04ca2dca0f6c1ed12ca0a044bf41ed84fe0a0c5a041ad92160a1450d406d83c2081411785b7025209542c9859504160814129825108ca3a9c05487850e161c4c879876325ee3c1403683c5118e479c0d1939b0c561042036cea70416095482e87ff0346111483a806d1d5a0b0415a81ad203630347ec41e1a2c6090c12081db8f820afa0d9c20b041a09520d4c743102a10dc0de8218833703d4882416f8d6a446c94c84d502de245407c88fc82df30441ae816f123a47c44c2416f86ba05bc4a6837300be2562061c98d03521eac061890909264a644be84c109aa25d44c3921306e6257a061c98b121226344a9819b035225b41ae88690b761d443c587f70922260c249897d029a261c4ba873906121d3435385eb071a161422d82d70c5e030c15c86148187260c0a6898712ea210441e85430aae1c143b780c2835326341ae8757035225b42dd890883531cfc4a9898d12120c241b9828f12bd066e17e898c831b081c88792410e3901beb06806f07d105e67f5839082c3098444f4155a33e154a085c0610721040eb1f810b0fc502de03080b70206012c12191e71b45040e05b863900c2479c0bf8c1f18f61dc4a1a8155043a040c0b086ad1881058610e9435233e5174470910282ab02dc030905f286a05540ad9427064d055605b806122ae18e44b940b780c2479c60f8c7b246202dc0ad8155096e3a0c124923b28f208fc5c6850d065207846614155816e479c60f806102aa1ab41c88e830492087491d9479188105560ad91e718f648c40258243042206fc05c8cc301360584923815482c3479c02580b90136056c05b806101521a448cf8c130bfe1a3417a848328c63fdc9a383890d52151a0adc06122ad05560aa868f0af2292a0aaca5f0d35042e10381ed1e3103860308339009a231c99a8742816f02dc8f38c7b2462536c3cf83270c2e174c2e68839113e14340c782a4816f479c63d92310c02330c08981db016e1abc4f6823304c6288c11e8b05090d02de089879f1a7a4b641eb40778d921b0a030c00502c24b1403b810b00c200140aa816102b605e4344818d03362f241bc8247016e02d4070832b01fa07e40d482e1145a52720d4c4732246523ca70419b821606340bc868b048a4f64135418d8d6205e6a57800482170df400240e186fa02dc087832a80c30184002809902c211dc8f38363013618fc0e187e680c300140b091e700c24b142ef4061800a058404c8363013605540ad84bb0fce1414070806115de01bc54d406180c22302070c0f301c1026612383e7000a05840aa815b013208745bc837d153605e4997846b02162e9a0bcc00506fa05845d3809902220872066c05b070e1bfa04cc00502c24b144fc407793f2001603b8149048e091463d8c1f000a55f419c808d01320f9c10e810309ee307c63d8245048e052403b957d0672023404c83e7043a040c0f380cd02f239b473182b91cee304c2008e7082f30e1c9e040cd83ce091c06687130daa344446b805b01a10336abe81e7070e0f8406686f11826543a066c03f0e261b5408d80cd0b4a3e8a066c03f0e1a1efc38986d50e161ae441a82b51ec502660f38253008a02640668e531ce634449b7852100661c8c390876f0daa1efc41a80d187c239aa066c387007e06ec38587130e1a1c7c35c86d50f7e4dbc69d8f2d106a3caa04ccf2f1cea3eb41c3803f2705001603b8149048e31ec0668045043a026427b8245048e052410e809900ee1f6c20f81e706ba02a4a6880d11ca639cc68883fd1cda224c2b58be7080e39c4254880900090346123814903ce01dc10e80992b86534204cc24700ee05240f38c7b01322fe465093390a2646cc89694b3015a52d2066c24700ee052463d8c1f05ea033404c80d102070abcae3409983ce31ec17a8f991cea02b404c939526720872002c0050f31038612383ac81a30874810809913250336068824700ee0524066821d24b60c7c1918111048a0e1495082470292087403b8c1f0386177c890836309de00b44e140d1848e01dc0a480cd043a4524123814900ee)) (q (ReplayFast.packedGroup 6 0x1754044803d01f6037426685db026d00f633491e7007a028c0bc93a0814717342e9803d002e1a540ef865d0cd217548f386ab01464e642c783ff234e08740ec40a38ba600f433485d523ce14342b893a1049a435405b8c1f2c1900f633485d30baa00f486a9646807b028c2ea865d0d5655142e9869b0be617d4456803d03c64a040e790eb1859078e32e8b8d007a0884051c6ab0cba19a45c681df22b600bc51d8f6e807b174c32e86ab0d3622b42fa954503be03ec2ea91e7014600bc33483e709ae544c01e40a38cd2197404483e720260afc26b84ef01460fd20efc0fb01fe479c0f185d51342479c26b85cd0ba6077c00b8665030e1a5412d8239121a246448a8913248a50dca344239a3ce03ec11c80fd1331096e17a8fde8473479c2ea8139268d078e334915683bf19a432e8b8d03be1aac1d541df8ba61974355869b0bea19a407d91e703c60d7c1b58237148a123c0ef41e38baa078a07dc5d529b60a2c07d86ab0d3617d45c6954523ce096c11c867109e2072c6788181052204dc14442919c06469c06e85230d26004c3e583f510910a2612395aa8473096c2ea828b01f6174c355869b115a17d42f98b8d2a8a479c334828919e20a4486a8c1f04724054a7190ea85233fdc8e98df907ce02c4292899a851308dc148425b8baa536c0f1d1e7268d03ee2ea85cd0ba6003ca6d80fb12c62cb400b81f923ce293c15584c104b61b843c091e307d60a241e7828b03c64d442638b3884b7536c17e896281f71754a6d91e7055613040c385d30b9a0a2c355867103960d7400b81f9001e09cc34a86a907421d343938309122e25bc47f91d104b6071411284f10302060ca9a82f312ae03ec4a543098baa0aac26085d30b9a0a2c355867106ba003c00b8273017a282414586ab05561304338835d0baa003ca6d91e714b2539c20690fe85570c2415585d529b617342e9801703f2003c139830b12c62cb40cc80bd0652036437c86e1024a049c3c08b151672478c26b8d0a86531754a6d830b12c602c4184430b8baa479c7fb8309055617542e685d3001e536c00b81f923da23ac3aa430985561754a6d85cd0ba6005c0fc800f23ce245c5278a5929ce068435483a1103a43fa155c5d5001e536c8f382ab122e293c52c8139061a266a155c35d0baa536c2e685d3002e07e4007836b165a258c42f8b392c7a0bf211bd5450d36462c11b88ac85170a2c3a0874d0c721754a6d91e7030e4d1c00782910d5204dc1d0428b8ba6225c31a86370c72197c32e86270baa536c8f386ab268e0a44184828b06760a34155830b026e3fdc7b784f103060c8c2878a8d0eee082c2a880790eea1bb2185d44313a10c264ee80f914850a461af836b14850a2e1b2928f14c1077e1af836b132906be1af836b061a2652095c5d70b9e14742b3843d235e17543028233046e0a7c18488c3025606bc0f280650a2a57d414541af8c0a175c2e791af087a14742b38233046e0a7c18488c30256086c1108243158904ae03381df09fa04ac7ae8f7b1a8e3b847be8f75035e14842a183b905221422184c5d70b9e147421e85d5048a0904963914711750bf60cc857c85f7182c60c416789b2059a176c01d07250b86017898883f716246d9417b82f6043208fc1fb023d0b5e2e083b285870da45e642af839a1cf2154c1b326ad0a9601786ea852f2344176428b9f0a3e342028ddc83eb092c0fa8234851309cc9068b2c850f15fc4f84277912a09d630584a4847f20042e291968117022c82c423d87b22322116d3af22f908a645f830d05f62522102c5f51155078e2fa8085116606246dc84bd0f290766a528776838339dc6f68fc326ee00ec205870b0e261c347cd86b90daa1efc1f083e71f4e20d46ac410983b20a5c0e0810883c34dec81f410d821a455c10241ad918a461a086c10d040a0df40d681e1121a09dc48d41e183c209dc41b41e181f223d20d6c28304ea4d7c0acc0f913910436086820502520df450b410d821a451c07c830a821b00bc19894db021a052607c89b8821b0dcc08680f91355043601782930d3e1714086835d01f223cc0d180b1179904360cb819911e500be017820502b256c407c802f040a05640948c4f142d00be017810d03c606b40f08149046614ec5204149855205220f0c1e1048208b40f19503270a09ac136818b030a1ac41ee41e1821a06b48f3939b045208b411f81e3270a0784377826b27a2110c11e8b2a83c304340d691e7273608a411f81e08453078c0d69503288d078e0d6810d0452078c1bc868483c708a408681ad23ce4e6c11f81e300ce08b4017822900c2092c08687c12c521952114c22d0c2e186408681ad23ce4e6c01784b71fd614dc1f48229047e0a1c1209473064e044c152857327761384078428780da093211fc6c706ce0db42db828312a908a611783790ddd06b6086802f045a06b411f8257155e3fac29b83e904521bbca39838511ce09945c6858b002e0a940c48a2484cb16bc320851c845308bc7f5822884af185c21c81dd0ba6005c1268b8d0cc608c4119863707f108fe017823f2a064e1412b86ab243a48dc11982411541095e9c29503047e06b4086822d155e0e14120920704d6062c2fc945a847f06b4126822f021a540c8a28067045106b6086822d035a0d7431284b7048655e4a819385228a09ac9e88554835b) (q (ReplayFast.packedGroup 6 0x7c01e80f722ae090c0258c1301c9007e07b800f048e455c0038243009602a42ef91e7234e307cabd801f0906546c1b0811d023647a49a340f781ee469c26640f7848e001c60980f722ae090c27784ed0a6e012c974830b02264cd408c832b007a54dc98c87190b6245e208cc3230532512a089d5ad25824e840b590e50226267207bd1570a6e519c8d695ad15520c2c9d090e524d228fc14b40e5aaf603dc27240bb92fa02fc5ad4007a34e001ca5480bb151e479c00380010152003c31e86750afe281408d811d23d102ee8d380bb048e090c00380e50232193444e8a048233091c121800701760394025957b09ca455c07bd4fb0905039602586732c4e05b401e800f015231ecabd8c1f20fe007c241827306c20e3c8ab84d7030e2c84a8d86a5017a047408b8a3109d2064c52740bba34e52a4003c247000e02ec0728857026d03961238243000e02ec07291572009039609b881904220ea205dc0070ff2022e35d80ff0456022c529827f1235022e14182811225001e003802f10e2232c003802f037e1ac4310821702962bba003c2472b2a2a3c8d391e7000e0cc4152913903c1001e1239595151e469c05a91e70486012c0df8007200a055c89c80550116205421b8342811708440e690e5202a44d4591405586a6280491c81d10a39001e02a80bb000e091c33982430fe2022c9b185b905561ea205dc007048e19cc00781f9017600945868c4b167e0a144be40bb848607e400781bf0096091c0548211104615d4135881505322c8c05d818b22621a448fc825525ba327425e859325aa41d202ac007048e19cc05494070bda193400782f5167e25f45b781a128d21d54373876d245a02ec02a4007848e19cc05491a7000e501c2f6864d001e0bd459f897d0d5228c405d80bd00ab15d41394007848e090c02581372262232c9b085750c39000602a80070002355a02bcc371811015601b80071aae015400593291f7e3f0c0808eee80ab001c6ab80331cea3efc1c387af00aa0b3416384f71f863e342d981cb145a14d42f18ff90c0a11147da8c3d2322039c7d2805701ee01648e28eee80af39d41668fc3058e3e3427b81cb089a3eec01b814f013237aa02ac007130100de0038d57000200dc1f08fa4806f3efc0038d571efa046401990e1041e16940a293270d9a3f0c35c92ff09ea11e42918fb4800f0f9c7cc845d0082019c0038f7d058239d41098eef05b23efa003c06703ce519c0568e7480033e640008e750a66532c3b287151cea14cc01b807529d206ea000c00102363e6422e8037065e0f1c19487651f4a1b5c7df80070102079c27e820f21d23df416d94ef1ed612dc0728deb01621d62003cf9908ba046c62c800700aa015c3ac8143016206646f584e9009655ec12381470905000608d8f9908ba00dc482832f078e1d943b086d70f3600047df855909390cbe9938fbe86530f3c380430b8b5a1c2401e95368327049458b411581c61014425409fa83649a4405401b8036008c04f811503250c2675e80ab1d990b9693b850510ba0fda16ac45d00850afe73a8e670c9639da0f7c2e500f6081c0f78d2f07fa34b2155c5c7056212ca148c02b27090a2e42a892113d10a262a2908084b70e6ca63425792e218a490f408f80ce0022021c0430012023c7b88e8f204e08048148593204e0f9477b901e811f0024021808f048640a481383e5203e150479e8f71235a3be434b82fe811f010c004902907ca407c6fd91ad011e46b41f2901f204e3dc477c90290a820bfc9ee8e030f7a520435c888d2045023e79e856b011e3be47b884fd05a9010e1f380099af6010c6b7825b1a2a00246ba94eb1aee095c2008d7284af010c6b7825719fa096c68a957d048e01a2004c25719fa096c68a80431ade090c69f856b07c235c41db8d790a42039c0048d7d1826091c6bb84010f5a35ca12bc0a904ad00262d1854108f6108c3c786c10ed200242804257808635bc12d8d15009e0f846b88d7904ae53ac0b88d75001a35f212dc1b917d635e412d80431ade0f8477b8d70808735ec1e2924907fa101c6b98d770512111422880431ae90a261e2828b07fa35cc6a382890136012c2038d770f660a4412180b92522479c34c820b1a7e15ac020852b078e1d7c3e6858116460d9c1b692d08523091c145d2491ade0a2c2038d76851734548fe8d6f07fa35cc4138d751a2a35bc5f588e48513164c6bc425b8b26351a12bccfd081a35da11cc40d079a0f84235902d205d06b634f8559035a1a0c33f87ef0c2906b634f859d0fae1f5418387e90359078e85184032155077e015862083bb00f401595971b7107661918a5a839f02fc2e540fb817e314a051c02b07a102161658d58807b3584015c02b007a4a62015c03d0146073c07d86ab005619c404284cd005e05e40ee8222810b00f405186ab005619c427881830302073c2e685d30baa0f8486a80dd010a004c29184bb03b20dec942824a83b31a6c5c6842117d600bc0d1953a8057073c01e80fb0baa479c32f88b326fe218c01541cf8baa469c2e981d9220e176c01e80fb0d56077c8cf867122e64cd40e78257048609aa0efc5d303b2441c2ed80a3007a03ec2e681df089e005c0e741df8bea185c96041d9809e00f407d84cd037a00ba0e7c4cd02f303f45e440a3807a03ec2ea80a3005e4bcc26640a3a3ce) (ReplayFast.packedGroup 6 0x52c0309157000e231c8f383e107ce000417a816b032605fc22f8fc082ff117c0bf4193801e2d6c33a813912f905fe0bf8e7682d7000415f816b059a05fe6ac8fa702db046c6b5416b9f82192c12a4157859a02420a5c3e7017606e431094f3029502ee0ab80bb1cca39dc306862107ce052e5f5895a817705ac3098007000202ec162814681770f84310800700020f9ca7591751422241c2bf80bb23ce268c058814b1bd905ae0008f7f02d653ac7bb83e1001a3dca0b5c001000e053a018c03121c1055e4988f7a829f376c2068f788297379423f8de8828f37b42068fbc826737242068eea823f0b2c048410980c2319a048c0990122042204ccfa918ce02447cd8001081601846f640918122319c04c8fa881230f9c6ac803322c6079c7e080910002046c294919107c23e9a08cc54300b248942b04091a9e6046453a93290122356208cd4f318ce026604c80010a52044e7e081c107ce315207bc33f0129024607b8fc109fa016446b86cd21e630241688033023606ac0898007222a37b47db83bb01ce0f042d580911e621f047d7411381ee13f4a7980010a524e7400f860b06ba12cc3088109048e29d4af58d59048200c402c811b0abe3cc446b85910d9a1c7c879917718120cdc2794109800e57ba07bcb591de103ce6a68d271ab2275c6a840e5a3ce0ce204bc097000e14ec356866d0042479c08588610cde1ab4336863303e24f9c95b4097800e479c08580971a1e217c9a68635224207ba04bc0612c4e008409486ad23ce217c9a68c7b160a189c4068929143e2aac0e78a9e812b0b6c10c402180420dfc1228007012a00bc01580611f510256033833117d64dec19884df012a0434452961904d902560d18f7880ff001c124406d800e5422034c62500d9008626f86ad007a217c9258021002601345ea915706621d9a010d1e702fe001e123804b000e008403484df25d219ca034c1bf00d2091c010803d23ce001c025957b22ae58ac35685ff09be225c1b183e708d60f840aa821103aa439432440698042479c1238c7b00d2455ca2b40698042001c121804b20fe228c98d4021848e01fc03480070042215c04a8bc901f24b1c332409580d206fc00382430096025463d93df20fe173c9c24095a58e001a010c09500fe008403481bf000e090c0258247012e039401287f9047e534c80a80f7203a070c89040e58422085c18f8299041602d608d8bc8812f091c04b80b5012a008412380e50ff204242bf8b0f01e50426872901a81cb025401080070096091c07b80e5230a4392072c2470096001c01080952af613541e140b5812a0084003804b048e039405a80f70ff216d207bd015134e1374abd40e580d203dc10880e481ef025401082470ff216d4079d1392029039604a807f0042012c12380b501ca40540b185b481cb026c77d8699100102d61238097a2ae0caa04ac24722ae025403f8069000e090c1238097016a0bb440b40e189ba10bc25c40d3963a257c1428b28816b03944004097812a001c123813309c2541a04ac07f0096091c05c87f910da08ec9d14085834a493203fc0010042001c025824700fe3e0424184072af613847c4407f8042012c03f957b06c6012c05c8097012a307c01080070486091c8ab84ef09da21b46178bef04760d6492b8879069e1a4424f9173175e11d203fc02100d206fc00384e1258e5132039c28713e9008604283e700d2001c121804b048e455c1f080d3004202e48988817258a01ccb03807f21ca11ac324402181a602141f38069037e0f8400382430096091c01180b5012e038430284410d620084a8188cd270a404a010d157088a11aca3d835510da2fc47c38f8300423d7a070d15700fe11aca2c8357119d01fe239807f003d034e1f0824722ae02140038445009611b423384e109de13b463d80b9183e0e54167947126520cac16e95f317de21b2042c24722ae001c042846b18260f9c03481bf0486012c06982ed102e0f84070936118f602e4012858d012e08eca3d90e506ae1b2c29282550b264b8a069c24722ae001c0428c13179203e433292c5034a00b4803408587ce001c123808501a6455c5e480f90cca44c440b92c507c208fca699607038d03961b3827881a7091c8ab8085000e2f2407c84e10cc90216123824300d206fc003804b010a2b1c0698430810b091c1218069037e001c0258085013a034e1088412810b001c2398243048e001c02584e109da13bc63d80b9185e29c411d82e7173d01a68b18069021a12dc00382430096091c04295790a0611d40799123222a29c4407823b021102160428069096e091c2598873082617f4158907d0b260ff4094906b05ca06ca042c069048e455c17085c5273501a625b824700d251c42fc9467010a0b2c12a8ee30202082a042c24728e2519c8b18f9b048e51c42fc8ef11f823e3cabc85070a3e001c22280850ffe0c0408f82d1116e31ec15040bba2ea53cc3108a1480d312dc123801f9c1a1e5c3c940078486012c003801f00d2479c29b85310bbe22b46278fdf2a6e16c498c933522f2232a034c01f048e455c09b401f81ca091c12180f7003e001c01e9319001e455c0008537015259240348c8b0c7a19d4241857f0d522f1405d811d0236034a072c007048e007c01e931901ee455c121804b01ca0d5473091a72af6120a072c007048e))))) (q (q (q (ReplayFast.packedGroup 6 0x45cc0ef86b10c4616b42f192c701e604ac12641059c5e299cb08882f09be49a2079d45b15060e12070c213014e3fac07080e31062058c4a882410d79038e8cb802521c9038610980a71fd638bc1f280a71fd64e8410980e1048209ac8a3853e81c3084c0538feb2742215c29f8577047a1ac418540a78e66038405383e700ea46b40339467037e188407180250352439489a807681c74014a5494f3001e280c1398b3d0a1625ea070c0e10482519c8ad40e18482029c003804700ce519c04394710fda04da069c04702820f944fb40a7814e090406994670825034e05383e7008e512403380870dba500a053d46701a60f9c003804708ea445403391ad037e4f2c67680a681a7519c06980dd916a0242069c0d328ce011c0338213037e188404e8733232d034ea33800707ce011c03a860501a607ec39994f3045a019c10981bf013a534c205848481a7519c1f3804708ee11d40338213037e10c426f94f30c0a451c11f40d1823a2842066c11b23d1026e006836280f720cc27e401180220034008809b09c21f9c28291e709c201eca26409b819a01ec54791e701a2284c4fa8909013627f2068c01100022a3c8f383150926064a066c07b151e479c4c68b7716a22d8c04dc177027101ee3589297034a13c425a92c7151e00448f3800d00f6281450789fd08ba477a03dc001023a03f40c9405582ca0184aca4053801a187a008ca8f00aa479c029801106f2034c04d92c700f5026e1ae81772ba61e4406182850d7e284c588839f022e0a3c96f401190024e6c0d2807b09c2446c40b92510d16004439d4053a3ce20049cd81cd140250a402e84e103b2014a03dc07b050a242407e897c80f7284c07e800e80bb4784345826b04de44c4122901680ab479c4b68b4f10024e6c59a805d0982138426c8b3f16960154a158b070f0607343d18a012426034a02ed1e713ea20049cd91e10d0e1ac4ae9944701a6017407e8b3e80bb0e2c34e91e712da2cd405f8b4f0b0a27d40ce805d169650ac1f68631025a1e0c3c3846109d61e8c2f48b07094e0ec45a2405d8d0e1794345813523ee03843e0873b0e8e09b202ad1e713ea04141c68b4f12da0674400939b166a161405f805d09b22d2c1f6927f024204b40698379045e01540df824880bb479c4fa91e10d62124cae9405b8afe000202bc4d709be00ac1e984d70cd231bc126404b809655ea024c4d7276100ee7f595ba80634b3c27e81bb0e1643cc056821d2bda352c77280571fd1005601883e71bda117c87b8de91bbe54a41da87990eb61d843ae82b90fa21efc6ec80151bca32846f484fd19323722018cde919f2016c01d80310dae1d943ff804880b71174024c00d1bbd00ee01d8de5009236dc16082b51bb632846ec4049807637946f48049001a16c429b8cf92bfe377c02d8ddb266a08442fc8011070207246ec82b11bba113ca9b84690c3d016e01987990ec21e6c2d340499bda0ae46ec85f9058a376a01dc049001a00ea024d637001a56fa01dcddf076a37a4a9487990eb61d843e8875d0f7e00546f6879b0eca1b5c35c803b1bb6331c08e86131b9245ec24c8de108f2471201dc41b1bd23fac67c84f51bc200c410885f9275a153c6ec872505623772018c4fd2ab2372200ac5c10b46182c15c82c518ea37646ed8157000236dc28c85f91b9100360008015006201ec0068ded00ba00ec6db94eb07c211fc6f2403b80f60b346f6400d802a00c403d805d0a421014024803b001a081c887870b0e261c4438686b90daa1f443df883500b60cd41f08f9f1f4e182c2d184490ac615fc63a405b87c23e72006c4050062003402d83e7066a353a006c00d07ce0f846a6400d809206e400a803100f60174290800d0225016e1f38d508093101400a814b006201ec02e805b0092026c73b963101a1026e1f3932907c203ca024c031080a016c00a814b00f6017429080490156034499483e11dce04047d3405b866a53ac736404982963edc737860b265213f408c8ee8802b00c42368171002a469c024807b00ba148406680dd013610140718115066a354402d811b040e4c3a08ac405022a353c02d86fe81c739bc5fe8e6c81bb00c403d90f9006205c400a840507c23e7c5fe8f9c819b14d4018846d234e012403d805d0896003c2bf83e1019a39ac1638f83056a06dc98f40cd8896106c23d809b01563444163820b0cd21cc45b3409b99f205b46db407b982605aa02ec03100f60cd47d98de90a8a0f9c0558d54806300c41f083e7000e01746aa8e7301c603347d1405d8062001c1f0805d1cd60b041638f7300c23e0a02ec03102d601341f380dd08d60174688882b1cdd0176018816b009a0f9c06e846b0136200c054805d0d9e35ac5e0908508020674a1c92628137026c3bd957c806300c40998db7068a0f846f083e702da33e2099c031081a39c47dc83e11f4201761f38d53264635aa018c05d006204ca02ed32900b904ce1f08de1068a14841f38cf9234e06e405d814f08d6083c30981f31bc9017601883e7000e01741828cf90202372202ec031234e0f9c27e813308d6001c67c8dc91bca017487c413382d6051a018d1a707ce02a42068d5307c23ee47d08521006202ac7bc8fb1265211ac0a38101026505ae0a5800700c2231c1f083e7009a455c0d2816b258e1384898959f24a22674b03910482d7) (ReplayFast.packedGroup 6 0xf9c94c81dd2402232c029404b83ba4a648f38039000a1ab401082f5065613c40c1804b087e19ac9a182f30c722094a14886f00ed012ea4481cb19860bcc54686950a6a03c41f987c107ee027c4088023115d00e601c8021009601541f391a7043e028c94c937a80ab028c02580210d5a023405580552532280a055c6ad009600e49e580ba811b012c01c81cb0d5a445cb0890e4809700e401091e706fe3fdc4d09347050a01040258203043e1dda025d1a72a1500e605186ad0072008402580ab011a02ee88b90e48157008429a83e12532216487280c080971ab401091e7014600e421f8caf177e012c17c8a7914ca0b5c0e3404b8072008405180a7228e088c87291a7048e380a01cc6ad1582008401c82ef039632bca4f92c92206012c0e981d5014e58348d3941680974d0c356802106fe21bc51d8076807310fc2fd85f70072012c01085350bc1012e010804b011b49a41fd912d1c05012e356911726f500e62fb81c50042479c0e6803919563fdc0c38a03063a4e0405e81790b0e1fec39486e704b6036201cc6ad222e10fc01c8535039a00848f3868d2a1500e621f85f70bf61784010d1e709be02ec01585d9238251040ca818300420bd487294c726f6096c14580390cbe072cb08931505de07140e68695063a534c12f86e124c500e6a2080bb005600849bd90e505ea47040c185d909be17fc925960b112d008623e84df23ce008401c804b18f601848c7404b817611f426f86ad238200ac0a881830bb203c40258023267a18dc42f83f10396288c4bb854b1519012e05d84df01e21f0423e91c1005651041988151030a513c941900700a500e605d802b2882008419886ad09be05448e081810bb2479c1f0846b2b0600e4030919f055e055201cc46b07c20f9c015833103ce176401c800b0096389c71b882b1a19012e168804b1b5a367c6d486d311b62efc1718d368097046c184804b015635ac863404b83c60ad425d8bbf10423fca01cc3e107ce0f1419881e7009600e4202840d018a0344144909f214a148425d8bbf07e60eec073808d00460b7c1718567084a3c442d4899681a3103405590c109f20032062c2d11b36369c6d088db177e0b8c699404b83ce0b44182804b1a12341c681840111b6341467b93b1055d012e019804b1c42388c1dd84011c3e12ec5df87c1011a008c16f82e31baa37cca51930c809700cc08d852105a216942a0882b0d9a1b5c71986b921e61f1c20083d5181251f46148e29018a031c4db813911e9008605d85d909be0104004804b07c20f2c23586cb004208e412c8e008043012c0108007282d012e02080bb0d5a510423e85d10056137c22291e714f20fec701863729ee012c65987c100421c5c301922303ce401c6da40bb89be1ab433586330c6a19cc1bf934309b6479c1f991c108fa206c0c2847707ce0f841e48a9901a2211401180d3049609b40dc91630422050405d40d3848207f4900889f1d0a4dec42486da81a331ec42240558cd64dfc3f8403794d603444b58b4d23ce136409a89f316a226a40ce80d3223e565432d80550152001c12288750d2600dc571829f24460b82069cb4d23ce26a45a884d9167a132c2ef929e81a304fc32180d105c2465c441936501a612f43bf80e1839a0d22069ca5509aa03fc59e40d181a2135c3da40d1969a26a400040a7808e3ea43108041008e010c30780a7023a138ca5040a7808e010c307862101a20102021c2c10083010403a8043011f032cae14041811e079c03a80430082029c0238e970a560f1c3ae87bf1cca3a541f285931d21023e03a808e814f01d416a404780ea029c7f580e105aa011c07180a72656034c7f580e100ea010c003840b07ca31fa023c0a71fd6038429b8047000e0f9c07940e3814e3fac0708537008e001c1f380e3208603ce2d885e108d2380a071c075014e3fac070804326563bf40698fcf088e21441f29032808f011c1f380a71fd6038407180d325d64cac04380f3000e1f049ee40f3800e4664079917301de4e841358105274209ac8a38278820b0a3c8a3894e81e737bc2128fce81df2a0c1ad40d381c6038400380a70a6e3fac1f380470b664cac983829b01e6034c8b98113020a03ba089c0a701a63fac8b993a101c64c1c29b82410231034e0538feb01c64c1c99580470a6e0a6ca3d8023222a038400383e701a64662071c0a71fd60384003853707ce011c07185b325d64cac1518087004a4f2c079811302824662089c00709fe04540c1818f049a2f94082c37928ae4662071c0a71fd622a40538feb0a6e46b41758a67030649a48e081c281c3038c0708605014e14dc7f5932b15b620c408240e381c2181400380a70a6e3fac1f380470b664baca2c8745010e1784aa7824d21ca229c26f949c81c3001c05385371fd6011c07092eb2656021c079811328b2038c872874523ce093433e88a70b7a06bca4b4113814e3fac97580872656001c29b83e7008e077c9d091732632044c1268115260e04663588236822b13fc45380eb2805044e0538feb03be4c6499583e7008e044c983940300461252089c2410226029c7f591cc8227029c9958feb274209ac0ef931922e603cc2d9800707ce14fcaa8813b09aa0fd439a40f38a6e32ac42784bf12450386053804725d2001c05385371fd6011c043821301c21ccc08290e52742)) (q (ReplayFast.packedGroup 6 0x3b6017800081d300dc017805a81c300bc0028073000100de002803701a603a4070857f000207b4248865481d327c42488b4081cf0f7c8e2850d225a07ba06ec4d901a64b1494b80370d3a1a1c8fb83eb01ba039c02e865513e227a42ac882881cf124c00789630fa62cb206ec4d9252e1a1c87692c5006e0014216814d086a0374070cc7913e9037606993a50662002400280dd0afe01cc03c896881bb17149d2833100820024002905111b2458495b81f681a703744d680e1152e124c24880d281c303844d681a50346001454e80dd025215fc249849115262a54270802d152209d486840e19436037407087df000a2a744928129029a2a4454b80e38c52073a070c0dd1526124c4d640dd8252001454e892501ba2a143f08a1b03460a4c17086b1252e2a5c54892132972333a06ec29301ba2a741bd803c81bb0b8402d812881a72a540a68a9280db01b466740d18332065c02e402180423c1a062d1251191030669a82c708a502ee0ce80fa813f54bc036c0190fb901760028909017654b40028909120a01b4481805d013e23c205dc90500da240c02e88f111f60dbc04fd1f111f901b60028909013e01b40d380550d6a241c1d7912706e60c7c47c805f11ed01b602e88f1000a24241b8890500da02ec47a409f80ba23c4002890906e2241403688f511e6043404f80bba40a23ea04fc05d11e20dc44828055120e0c4c9df809e80db01b4002890880db01b40a680ba80db017403684d51fed02ee02e8ff680db240402e88f109a224142bf86a119c623f42c2806d11fe02ec47c862b06d23db419e87fd100a089422a87d90bd217bc2cd890711ee36f401740bb845e4aaa036c9050afe191c02e88f109a223f42c2929911f6061c1b794d920ea195403689072a4616340c29207284a1f3a036c05d11e220fc482405d80ba0154002806d0bbe23fc48489070b8a24142bf84cb21a21364481889511f901b68d4805d818a0014484890511f6017403688ff258e241c2bf88e880db0174002890911f60db4062806d01761724060890309860e7417a950d04510176002890911f60db45e4865501a2240c02e88ff00da02ec26185c911f23f2c3fe8741251e447447b828d27c6456202ec00512121384963890722361a1ca2388f900be017447b40d18caa2f2406088ff1ab60342060c4d9000a24242e492c501810346a72936511f2001448492c7120e017c07088f6818b001448486270c5218ac48188f9018a0344a238bc881a3001448489050c5623e43148903018a01b447f857f258e531c4d788fa818b0dd40b340c1920a111432385df09b224f205dc9050afe172448080c10d6201b447c862b017624143508653100e1d2c251929712050306246890680db01b405d88fb120a23d45e4857f09960304481827b11f903061bc84d91f1102ee1b688fa816f02dc07c80ff13fd02de94c814300aa001406080bb016e01e45098a150506028c4fe40c189aa130402a837101a603141498079141a030406840d38d3e17140cc80b105860dc4264915701f20dcc4f040c581761354260837100aa0314068d2d7024e03e450640c586e201540608b7524aa1f8457b9261164d030637d88070dea1e8446f873716c102ee02a8005017603e450a40bb89aa001405d80f9141d02ee260831f000a03e450989d90bd627f41de929513cd02de02a800505260ab494c84d5029202ae09486a506e2171405892550fc21324053ca7b24c22a2a051c2fd0dd2477204fc5c50359025e08d800880bb073402e408d821a016a045c27d0b0e1ca43fd81c500ef086c023822080db0de4034c22f00710026020800880ab069c35a8055224d016621d80ed14da099c27e405582b60c94017800d064a4a6419081a70d6a001402a84b5095212bc25884d510fa2e3464a8c470add0156192804b805e0126006873480434bdc02c91fa80371c1c9d98e14800b00848f3801b03be00148ad8ff714ca4d1c18789a10082002409c811b10a50016002801b09ae13bc01086ad23ce19a405394db06f619a40ef804900964f840458fa88097469c12388930f6d0126802888f01b9006e046806d000a13bc01091e70036012c0248c1f000e042c02a8097147e02dcb064055811a00148f3802109de01b400d804b0092001c08583e9183e135c35680e9065656f407691032c1a28fc43b8054809303a4034401b811a01b400284d709de00848f3866900c2027c02484d309620fd400d860100ed027e20e89a50c162992046c00509de03a401091a707ce01b49009005001901de074832a80db01b403b807f805e003203bc02100da479c1928137001901b6010800509ae1ab4148802b2ae210ec01e806109de12d48f3887d00d304dc39a4057883a0b346e24055ac4e589463d89c50591012e0028057009207c42694005800a493c02586ad0ce218d40368005004200f435681b104a1012e002885f000a1ab402a915b009600f401091e7036201dc637839100d2026a03bc0050ce6008401e86ad0ce218cc2f085350362492c02a915b0096093c5f6876680ab0014025803d239d012e002803d00421ab48f3915700aa012c1c8920080ab00f40d8404b800a479c1c88222807301fc126400583ba4a64002803900421ab4025815106625224a0681d5039a0b8c2c788970cbe14ea002d1e700720084002804b2652) (q (ReplayFast.packedGroup 6 0x4c149807b19be04a203dc7c30251019e149805f000a124c558405f80be455c0028655002623b4033405f800a0d7402f80130caa019e02e81a1137204a432b81a309cd017e00289b900ba04a41be8373131e1f844d5405b8006001402a86b500ba016c94a914722ae0c7c03092e304fa00045fa857f28de4c7a02dc05d0d6a01540028003021a04a432b89b90526161caee92550d421f544c787e906fa059c88d89b3105a27fa001c05b252a000a02dc05b00be09cc07e89be80bf016c570800515ca017c571806700f62b740a68adf15b2182c44a407b80b626fc02f849115c5019e02d89bf00be2b8c033849115b9019e02d800515ca2b840a68adf094a2b6202fc05b258e26da02dc07b0732016c04680051002017c86d929b09221d3c3f482850136124c46f806704e501ee02d808d061a017c03d894502722ba203dc005011a0c3402f819f00f6251c153893a80f70234186805f00f615fc4d8407b800a0234186807b00bd009e35495190ea61f643aa87890dce068401390ff268a450c05780d2811b016c02f8399063a01745e489cb000a273403cc57f0fe9019e49f814d1281016e04692c700b6019c01e946100f10236139805b00ce00f402f808d139a172435880dd252e271c44a89c0811b03f4139407b82722baa02dc067007a251c02d85c904e6017496394ac80b7016c06a8441126a0bdc3588067007a251c02f807b121a4b1494b805d098225042bf889504ad01ee41d805e80cf023402d80d5088224d403d8273000a251c2e4805f05ee019c1bc890d099e15fc32c406780f609cc0468005128e17241cc8067070a18ac962805d09822442046c00500f609cc1ae805f0d520a14a8c874f0fd2023404f837900ce18ac2e4916d09824b1204fc00506ba01e2046c05f0d520d7414295190e9a1d0402d80d50d621104564807906ba0de494b8067251e2be203dc35d000a4b1c03c890d01f2017203cc05f0d520a14a8c87530fb201e451c8ccf145d01e602f86a9050a54643aa86e719be0bf4575405f80be001457e405f82b228d44e486470732017c9638afb013e4a6c2e2874f0fd21244579814d0b322bd202fc27301fa2722001c0670006001402d80d5139a01544e59147063e017c4dd400380ce01e402a800515fe251c0ce805b01aa2a3c51c9147024a0c7c564828f000602fc575407980ce01ec02a807915f501ee033805500f6251454787e1146d01ee033807980b603545479147063e017c519406780f228ac547806715aa26f4569893715961eec566407981f226f2033c055000a2b5c03c8067145501e65658ad319be24da033cacb15a6001435892c715ae26f4139836d253617243a787e9253a4a5c568405b83ce016c02a807b00ce079c0868afb139601e40ce800515fe1a842bf867915d101ee03381e700b601544a2406780f6035c0f3810d000215fc002806680f718140f38313011a27242488af3001201ec196408d83ce023400289cd000a2bf44a387d315d5035e4a180791391019e4a380791399016e009800500b6019c06d80d701bb273466f899081af0434002800100b6019c00980db01aa10ac03c87550dce15fc06b8a3880b7019c086805b0021019e002801301b6068406a810d15fa0034351800100ce272418b80790746352c3aa840b2b49036e0868943000215fc002894681ab001453f808d0251034e2c287788177234453e40a3807a1aac1bd8b72813f2bf41b68ae08137251c1b6893880e701744e7828513a901b67cb840b1bd101661638e80809751ac10e4037801a466200cd5d70001004e00980d3003225a44f88a0b00f20cc40044019802600dc00280d300b201b400c80db13e9006600280370026016403680d30afe51143ee804b12c200644b3404b800a00dc009805900da034c0258b2f13dd012e00280370026016403680d30afe51143ea87e900961dcc31484c513d20c6432880790b8600244218b2c80db2d444d48b4916661a8404f404b802600dc00280d3299a012c02c806d00e62d445a4896b01c62cca039c0a30afe51143ea87e927d1016606982e127360a0c2ac8961094a259a025d4cd12d2294c5a78b31168e2d3405881990d3e02fc39b812707da1e943d387ab060e1b943be87870dfa0bf406a840f082e4b5c104820d0d06192c30a4013805e003402c8013183e001c02586b101a601cc63084fc80e7307c08583e9256e039c687406d94a6295c526806d14a1004e01b8059005e001402483f507e6004c28291072c75016601786b1006e069496284b500924b1c01b80d3034a1ac4025800500b200bc054800700ce01cc00692b7020501ce0078963167e2cb405d89ea809700bc35880370bea2efc024804b0bea00dc3588bbf000a00bc0338001013601cc27780dd09ca00b4084851681bb00340008005258e257433a404b8bea00dc3588bbf000e012a06dcb4f12da1f4c59a4037806e053406e9346814725b40518b34806f03740698187006e00bc070896913e2294c5a0807901b6123c00740db800a2d3c4b486b109aa4ac40c28b31017e0bf437086e30f021bdc0a98b1923de4b2c1f587c1085e036c20b8cdb25422b842c182e904e1038601b802f01ba061c00280d301c203a44b68a57168a01e408380d70dc21b943c080ed091e19d426a8b3512da02fc8f183eb23de2c741c581250935) (ReplayFast.packedGroup 6 0x37d2011c1e700a200c40338399003a06e42048023056a00d405782510072023c2c9857a806301840f381b9007600c403592f50e261d8c02883990a4e007403883e92816094c97385931fce532c03d4071837200ec03592f50e261d8c293801d29a2000420580b519f100c602883a7012a01840288535037200ec03e821d001a1ee465c803080a3079c028807100cf007401d81b9081221ac033802300d60ad45f080af0e1a02b42c987bf088a06342b186470c0a177a038c051004606e400e807103ce443c38687bf08120ad405785930ac6181401d803927b6023a057c01d058e3f62047c023221e1c343df81b9003a102401a886b0a6a164c2b1818d0c0a191c0bd85dd038616b415d90df118d01c602881b90076436410e405180c2079c0dc803b016201ac97a87130ec601447f7808e80a306e401d821d0162079c293806b25ea1c4c3b180b5012a092c05f8231056a098401d8527037201ac97a87130ec60fa40388051012a02bc36f815f11324712057d4cb015d02fe0dc803b07d2087461393f505c62f248cb87b9089e177c24894ab220611a40c840b5803a06e4a6594d08163018404a81b90076087412580b12b7a074413181b5065502c604a82b50076007467d81e7007606e467a92f50e1a1efc00e80b1271218149fa81750ac63d8c2c98ff28163007405a80011bb210347b340af803a06e47f38749081a3f8a04ac01d18e1023e00e803b060501ee00e803b278901e600e803b277900c62d685dc804700ec163820a803b01e401d81b9011e01e4011803100f6024c00e816a81270434930809500bd01ee03d8079804600c401d81b90446087493c8079012602ba03cc09b00f1024e1d383a506e62e7a00ec09300c2007402f40238046024c055c09f064d01ee0dc80f700bd008e03d81b90076088c10e80ab015e007699c801d004600c416d9307007201a41a6945d03ca2e3407281ea815f00c401d82c70416095402a82cd1ad60f8483140ab80f65412053cc670b263ab203dc031037200ec111821d0136018403d409b98da0b6c2d98535039628b499c85e30c322e3400e858d2c2d01ee01881b90076088c10e8ca105b608d4125833f0466098498e829d0a0e03ac15990c5284a0324239822680f314d4192831f014e4cdc983846d06ed00fe007857f032500c601d81b9007e00c416382a88063004c03c8031007e00ec0dc95bd00d24c1a03cc03f00f200ec0dc82c72196319a03cc013007e079c0dc852f007601ac16380790376082c88987128063026c03d81b9007e00c4055805e8063026c086807b007e00ec0dc806b18ce00c4988801d2671026e03d803f0372026c05581b900760872055c44519420b6c5c280c1014f49ec01e95ae813706e401d806b03ce01ec01f821d259e41dc0dd870d015a1efc163803b0372082c12a95b320ba51f4829403f807e01ec04d80a70e8a4f4402f40a7813600fc03d85b30076027ca3d863b062200747158b8c813f0b6c02f409b807e06e403d85b300760874636931d01360dcc304409b837200ec10e9339003a32842d982d3171901ee03d8093807606e4047cbeb002501ee0dc803b044500fe03d8061007d01ee0dc803f00f6570c0f3815703fe03dc01d81b92c0607a450c407b837200fc297807b29661e1438986d503fe023c6508475101a003c44d811b1bfd023e03d81b9296607fc01d821d002501ee01d82cd1b3100fe01f803b0372570c45c81ff1f5100fe0dc82cd1e2d00ee1f3803b007e015e1638254807f015c1608075001206e4967803b019601d401f82c727821c4c38687630f7e15742c98129271608547f78efe80af032cae1803b058e3e02021c09300563fe201dc3e7008601840658057008600ec0dc84fb259e06ec38687bf011e06e496780cb1fce57942c9812927160854779405780ae01840214057819606e402180570396026c0e185df0026022419f824b2b0a4c1ca4e82f1063e1b7c0af807a8137143ca80403b808601840dc80010a5a032c20f81bb0e261d8c046803b0085015e0dc824b0f82015a046c41f296652a41e340678372019a03dc1cb0b66177c1a0887f052a0e14270949c80f306e474d4067858e420a02fc4fd0025015608d820a8033498400140138026001402f80550526006403384e109aa01e4068807b2bae02ac0948ab9154e073ca158127017e1a043c5811708c501ee002801300aa0a4c00c806709c2135403c84c1025201ec4998ab9154e02c415b942a80f7001400980550526006403384e109aa01e409486a5011a026c03d8894813704a449692330fc2029a046c129124e48cc3f0800324c22a1a03dc6290d4a161439b84a50b961e8c303817d08ad01e60948a27144209dc50e406780262a3c1564019a532004e02f8013033e019c0178019011a004c1b6801980220064033802f00be004c0cf8005025201ec8f5875500f2004c02f819f00ce00bc03d808d8252068c4bc407b800a46aa03cca27034623aa00cc067000a00bc00c406780ce0014499805f00260a4caeb81a32809019e03d808d09c2019c149805f002604a4142831b00f10236094805f00260a4c03d83bf0ea61f6400291e10d0e026ca23808d002604a41df874f0fd2068c3dd857f110e2a1a04dc0130d52000c2cf857f002101ee02f800500260a4c094807b011b1eec553407b80be)))) (q (q (ReplayFast.packedGroup 6 0xf4497820b023600c2011d38501ee032a010c01d234e002400e82412652045c00680dd258e03e4097401d87ce0084128801d001200f403f821d0046009401383e10ee9009e02880590592164c6508026804b05ac20485352b5d008e004807f043a0084128804d003a3a0c01c88c7001a008c30c8617008610f42368bcf0a9602d40eb855b2b3e036c0509105069a03d2011c21d04a200e442d82c9194211cc0ae811302360372010c3e70042008c03080090c3200ac29a85e30b5a311c03f821d064604a4025402380c2002403f81e7043a008c0108323002e0cfc1134023810a0304019811b013500861f3806104960f2c004807f043a008430c802b008610f42e7846d016a075c2ad8133068d0086006800900fe0874030824b064600841bc8017194203a4aa6888908e602c474480c8804300249c2806100fe0c8c006801701461c0a00bd34f10ce324401184f907c23afa00ac06b023a5752004c009002a0464004801505ea00440e28017008e4e042c394c70ff61ca43c4800d07d20f3c906828a802f0004004801505ea00440e2937b0446030403a8613298e4e0405e8587011614441f386e713e602542059530802b002417a801126f601c4872401180ee017a004c011002a002404b80dc801300540088009026e479c2ef80170826045404b88852ba9002600b8039002200540478007000602bc0208009012e017432a8fdd274e033c03b80b513b6288c11640178022023c1208015000e002404b805d0caa3f740678077037e06f4012813b1c0a381c11680b500e6164c3a28def051e278c13280ee8023005400b814f002a0cac008940d0662005c09e94290685005e01680390022503400a8021002e00dc02b812e806f0054008802d007200840228017866206f40df940d065604f405780ad11a202ec08788792246005c23a84710cc6298a010c011000e005401b8015005a00e41988011037a06fca068007008e079c195813d015e02b405d800528b200ec43682550416237407e8055004100b61988011037a503419581bf048204340038015006e0114016812e808b03e406e40378076037a008c01106620cac00a814f028201c402294310685004600a803700223a0c01c8251066201bc043881729c501be30481470f8203fc06e811b02990046741825106620cac1e583c9118e0394087801100864cdc53181d31545004612888c7003a0044028403780c200dc036c24b0f8203c2034c7e50046102c433403780c20054002803700770f2c32d818b02620f9c1f09606806f037c0a8402782aa003a008c01109c200ea00ac037000a01a4a068007008e003401380010bbe024400a840b1a963b940808f9680d30cc4195800d004e4b3c04680050bbd009e0028027006f01f40038036804f0cc403481bf281a0cac013945914c6330c0c48183001a07ac023806e804f01a4003811f0002024419881e7088a003423a80bf224621e4a24887b000e54a402380010a520de4379847900da182c013921b2bc501a6060833103ce0cac168844500d250fc03d800d012a279403cc3e500f101a6195833100020304290808d03ce0504304821d296207140e98409010a0004290811b001a0254534814324160e1403480a9103e052cb1d8e3108d2066a046c0c103ce0b4408883db013208743058c990f7a1f14879876308de02341f192e08103205c08540318416095478080332096020436b87c7197e00c205fd5eb08163d82047c009008201f404780bf1102088c552406b88ba1164035409b87c201e40a285a501321b34021809b0f1a0414083406980ba02f406c86e110ca1c9c12e89f0800701a4001404b8096000a02dc25300b505660b08002808b011400140df84a6515a00ec01d01bd055e00e88e282ab00747674025804a000a0a9c349000500a6014800282a32abc001414f84a640120a6c01d26f9052e00e94008293094c3b54017802e000a0a3d201000505069f08002827f2134001413d9046000a09dc2ed000504e63a18002826b094c92f413384a604f2097c2530cc904b6129853e8143094c05040c7818e000a095d5fd000504a61299280824f45e400141258862000a04ec09d0005048612985488233094ca694117ab32000a08acec10005044e6b18002821b0a640014107803a4cfa082c01d1011040e00e963e81ff0074a7e40fda34a000a07dd1c3000503de12988ca81e7179c00140f1803a3712076cefb000503ae2bb800281d3094c5cd40e784a65372071d4470005038612981f881bb094c5e440db84a60aea06bd3b700050356450800281a709bc00140d184d2000a065c26b0005030600e8e72817f007474a40b583a2000a058c261000502be1198002815b08c40014095803a39a2047c01d1d2d021600e8d1080fb0074732407b803a390a03cc01d1cd501c60e6800280d7007475840678a9a3f7a02bd2c7034a138488d832b24a2567c042868928060bca016c12f09c2069423b8165005a4cf2028c01d05963b6a01dc01d0c96193a013c05d1346284450a89f3004e27ea011c891003b00740118012803b00740ff820100f1007600e803b03720cca01ac253229100c678282fb20f9008e01d81b90446008c02b805100c2008c00e95e5006a102c018405180c2008c01a852d0372007403c94f90062033c6fb8544806b00748064031803a) (ReplayFast.packedGroup 5 0xc00d800704460224005801123924e8400e85cf231203cc095813f01aa05640c2818f119202e447784270189006e001800b0012006c00e80090b9e000c8c4800f005e0044005808f0496056409681d5235e204a00ec00900061882007c0090c0a002c001800f0037011c00883e92392019a007ce85259e030404a841f0026088c22e87990eba1efc60280788007002c004801d004a00bc0018047000e08440de800f0c3200ac98c93bb2a6e0fa42d885ad01ce04f409c8127048203b40ed801b1645003e0048025005e000c108801d000e4e140118241004204da001c009004a00bc016821d0112003c01380611d060f94102810b00ea00ac00e82f500165654a8980f70206000c01f8b230ab900b6013801d0012003c012802f0646002ca1f91c9006a00ac017806100c6000c09b95950da1003e012801d001600240ab9503001e038409b91e701c62c8c0168061014e0952016c01d0016055c01280e1001214ec12580af1481009600e800b001200940238007005a18640158c472a6e0fa42d885ad0f3a0844423402d80160bd400e94a90002001401f40258002007417a800b00120254012802b08ba003c2bf840b0c7a19d40668a04804b0424add401d8012002c00e802f004a001c10881bf037a00b430c802b006200e40ed911b125d00c6004802d0056185c30c8025008e00740178211000e090408b80dd001600241f492c72c520e140909119177d00b6004801d005e009410880070646002c23a9115005a00e40529624805b00240059385008e001c12080cb01ba0fa4b148fc90d6254ac245402580120074017800b004a009c0308039087a504c0438080804f002c0364025805e0c8c23a942f00c24454034401d80120094005801d000e009c23886190092135427784b4804f11a40294025803a001c0008009001611d40128327013e02fa012c323222a02fa00ec4450016002430292cf0182025420f83c70eba1efc00e802500c200e4204843d0a7a460c0f380aa804b002cadd401d88ea0eb46338061067e448a005c00b0012077c3108535004a009c004800d005e009401c800b0c4214d400885cf08da056406e80f9025e00740038168804f56bc8d382bc804b002400586210a6a077c01285e30be23f7a012c009001a002c310804322e6077c2368ef5003a0904310853500224e848b98fdf239a22b41a58578803b0024a0b802e8017007400591a6804322f407b80d280170024010803d00720074994804f0a72001c023807f03ce0034012800b087a11b429e8169125e095410583e105fe3c049124025801200740238021001a4ca4027853900fe079c1f092c70012)) (q (ReplayFast.packedGroup 4 0x70c29b8e86801f000c0048047001a004c27e832d05b600642228b97001e00442fe81b314920ac430584b2802300240238003001a004c27e832d05b611145cb800f07d2001c12083a72a3a49cc063841d2c5226943058fdc801f001c0009529003e3d84af58091078e09043ad871f26e23c9a006c0050006455c00780030012458c1b9800d0017079c02d8325063e002c13e816f0185002e192831f0015003e001915700124ca409c80eb07920f2c0148153000600648b18325063e001c0238241074e02740688125145a020c31d80fb08e613040068325063e079c00785650022046c69b8d431b4a4f546cf4011864a0c7c02e8fdd0ada00444cc899f077a2652008c0b723a9003e00592e2801300240ad800280130024036400b81f2048a004c00302b6000c006800b001211b494c400b84a20e9c1d2837303ea0c7c0494009875a0f9c00b40038012000c008800f005e0084003822300ca04d40018009001e00bc010800704464e848b98089011e006c00e8011001601c409f838307ca040c10285b12a2604dc00a87b129c9008600d800f01ee000c004801d0056006c9dd80210a6e22b47ef40218012003c0178003002201c400e802b00364eec005808f0496204c0c88383015a4dac081401b8012000c0058011239204d4004800f005e) (q (ReplayFast.packedGroup 2 0x4400780010386039c35a8bae8003000c8ab80030012011c00683e90022003c0a484fd00260c7c23a9115000e0dcc00580bf0001004619283210026332c27e400f80060024023800d07d2003c10881bf037a04e40758029002207ac05980d68023000c23a80b30249003e0048047001a0fa400984fd001e) (ReplayFast.packedGroup 0 0x3228e000c547800302e6000c5478005001a0024023800307d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32306 : (runProg 6 (evenMask 217) (s32306,get4 s32306 0) p32306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h38 h44 h76 h86 h88 h90 h100 h102 h104 h108 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,Z7619,(R u1 Z3 1)⟩,⟨Z983,(R (R Z5039 u76 76) u120 120),Z983,Z983⟩,⟨(R u38 Z1932 38),Z6218,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z3063 127),Z6976,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4180 u120 120),(R Z7738 u116 116),(R Z165 u36 36)⟩,⟨Z1200,Z5236,Z1200,Z1200⟩,⟨Z2235,Z6459,Z2235,Z2235⟩,⟨(R u63 Z3240 63),Z7219,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4745 u72 72) u76 76),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1400,Z5601,Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6721,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,Z7344,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),(R Z4892 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1542,Z5966,Z1542,Z1542⟩,⟨(R Z2775 u22 22),Z6830,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3680,(R Z7512 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3980 u72 72),Z7644,(R u65 Z27 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5068,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2105,Z6259,Z2105,Z2105⟩,⟨(R (R Z3121 u108 108) u116 116),Z7003,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4444,(R Z7773 u116 116),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),(R Z5287 u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2317,Z6538,Z2317,Z2317⟩,⟨(R u63 Z3266 63),Z7242,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z4769 u72 72),Z618,Z618⟩,⟨Z1427,Z5691,Z1427,Z1427⟩,⟨(R u49 Z2542 49),(R Z6762 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R (R Z7395 u116 116) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4918 u76 76) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1630,Z5999,Z1630,Z1630⟩,⟨Z2912,Z6859,Z2912,Z2912⟩,⟨Z3733,(R Z7535 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4047 u72 72),Z7674,(R u10 (R u1 Z44 1) 10)⟩,⟨(R u86 Z1107 86),Z5127,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2134,(R Z6354 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3165 127),(R Z7036 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4543 u120 120),(R Z7837 u116 116),(R u15 Z315 15)⟩,⟨(R u26 (R u10 Z1302 10) 26),Z5432,(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨Z2348,(R Z6591 u116 116),Z2348,Z2348⟩,⟨Z3324,Z7266,Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z4808 u72 72),Z669,Z669⟩,⟨Z1479,(R Z5740 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2597 49),Z6782,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R Z7432 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u86 Z909 86),(R (R Z4958 u76 76) u103 103),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2965,Z6911,Z2965,Z2965⟩,⟨Z3795,(R (R Z7565 u88 88) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4100 u76 76),(R Z7702 u116 116),(R u65 Z115 65)⟩,⟨Z1167,Z5173,Z1167,Z1167⟩,⟨(R u10 Z2154 10),Z6402,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3213,Z7201,Z3213,Z3213⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4688,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1375,(R Z5461 u120 120),Z1375,Z1375⟩,⟨(R u112 Z2387 112),(R Z6691 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3392,(R Z7308 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z717,(R (R Z4851 u72 72) u103 103),Z717,Z717⟩,⟨Z1503,(R (R Z5835 u103 103) u120 120),Z1503,Z1503⟩,⟨(R Z2671 u36 36),Z6810,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3637,(R Z7491 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z966,(R Z4997 u76 76),Z966,Z966⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6170,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z3015 u90 90),(R Z6950 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3837,Z7591,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R Z7628 u118 118),(R u1 Z10 1)⟩,⟨Z987,(R Z5045 u76 76),Z987,Z987⟩,⟨(R u38 Z1942 38),(R Z6226 u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u44 Z3079 44),Z6981,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u100 Z183 100),Z4248,(R Z7746 u118 118),(R u100 Z183 100)⟩,⟨(R Z1205 u22 22),Z5251,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6486 u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3249 127),(R Z7225 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4750 u72 72) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,(R (R Z5629 u103 103) u120 120),Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6727,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z7353,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4901 u72 72) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R Z6836 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,(R Z7518 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4000 u72 72),(R Z7650 u118 118),(R u65 Z31 65)⟩,⟨(R Z1044 u22 22),Z5089,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2112,Z6290,Z2112,Z2112⟩,⟨(R u63 Z3127 63),Z7010,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,Z4468,(R Z7791 u116 116),Z247⟩,⟨(R u26 Z1290 26),Z5292,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2326,(R Z6557 u116 116),Z2326,Z2326⟩,⟨(R u63 Z3273 63),Z7247,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4777 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1442 u90 90),(R Z5706 u120 120),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2546 49),Z6767,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,(R Z7401 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4924 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1653 u88 88),Z6015,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2932 49),(R Z6872 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3739,(R Z7542 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4062 u76 76),(R Z7683 u118 118),(R u65 Z65 65)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5136,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R u44 Z2139 44),(R Z6363 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3194,Z7178,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z343 79),(R Z4624 u103 103),(R Z7841 u116 116),(R u79 Z343 79)⟩,⟨(R u26 Z1306 26),Z5442,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2358,Z6599,Z2358,Z2358⟩,⟨Z3328,Z7271,Z3328,Z3328⟩⟩,⟨⟨Z681,(R Z4827 u72 72),Z681,Z681⟩,⟨Z1483,Z5745,Z1483,Z1483⟩,⟨(R u113 Z2632 113),(R Z6795 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,Z7445,Z3596,Z3596⟩⟩,⟨⟨Z940,(R (R Z4963 u76 76) u120 120),Z940,Z940⟩,⟨(R u100 Z1752 100),Z6066,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u26 Z2984 26),(R Z6918 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3810,Z7569,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4120 u76 76),(R Z7710 u118 118),(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R Z5184 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,Z6415,Z2168,Z2168⟩,⟨Z3222,(R Z7205 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u1 Z426 1),Z4708,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R Z5486 u103 103),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6702 u116 116) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7314 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4856 u72 72) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1510,(R Z5844 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R Z6816 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R (R Z7498 u88 88) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z971,(R (R Z5004 u76 76) u103 103),Z971,Z971⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6178 u88 88),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z3024 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3847,Z7596,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R Z7632 u118 118),(R u65 Z19 65)⟩,⟨Z998,(R (R Z5054 u76 76) u120 120),Z998,Z998⟩,⟨(R (R u38 Z1950 38) u40 40),Z6234,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u44 Z3088 44),(R Z6990 u118 118),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z201 1),Z4326,Z7758,(R u1 Z201 1)⟩,⟨(R u26 Z1239 26),(R Z5260 u103 103),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2252 44),Z6498,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3254 127),Z7229,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4756 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1408 26),(R Z5651 u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2532 113),(R Z6750 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z7366,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z752 79),(R Z4906 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5983,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2860,Z6842,Z2860,Z2860⟩,⟨Z3703,(R Z7522 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u72 72),(R Z7657 u116 116),(R u1 Z36 1)⟩,⟨(R u86 Z1052 86),Z5095,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2119,Z6306,Z2119,Z2119⟩,⟨(R u63 Z3140 63),Z7015,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4503 u120 120),Z7804,(R u38 Z262 38)⟩,⟨(R u26 (R u10 Z1294 10) 26),Z5297,(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨Z2330,(R Z6563 u118 118),Z2330,Z2330⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7253,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4782 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5729 u103 103) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2550 49),Z6773,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3563,(R Z7410 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4930 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1657 u88 88),(R Z6023 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2946 113),(R Z6882 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3763,(R Z7553 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4075 u76 76),(R Z7687 u118 118),(R Z87 u74 74)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z5143,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u10 Z2145 10),(R Z6378 u88 88),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3198,(R Z7186 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z370,(R Z4648 u103 103),(R Z7851 u118 118),Z370⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨(R u38 Z2368 38),(R Z6623 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3353,(R Z7287 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u10 Z690 10),(R Z4836 u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1493,Z5752,Z1493,Z1493⟩,⟨(R u113 Z2636 113),(R Z6800 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R Z7465 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z950,(R Z4984 u76 76),Z950,Z950⟩,⟨(R Z1786 u36 36),Z6079,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2997,(R Z6929 u116 116),Z2997,Z2997⟩,⟨Z3823,Z7577,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,Z7722,(R u65 Z130 65)⟩,⟨Z1181,Z5192,Z1181,Z1181⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6438 u116 116),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R Z3227 u118 118),(R Z7211 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4733 u72 72) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z5493,Z1392,Z1392⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6710 u118 118),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3418,(R Z7319 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4878 u72 72) u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1519 26),(R Z5860 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2739 113),Z6820,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,(R Z7502 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z975,(R (R Z5009 u76 76) u120 120),Z975,Z975⟩,⟨Z1917,Z6194,Z1917,Z1917⟩,⟨(R u127 Z3045 127),Z6961,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3860,(R Z7602 u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3974 u72 72) u76 76),(R Z7640 u116 116),(R u65 Z23 65)⟩,⟨(R Z1017 u88 88),Z5061,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2002 u40 40),Z6250,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3110,(R Z6998 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z226 65),Z4352,(R (R Z7766 u116 116) u118 118),(R u65 Z226 65)⟩,⟨Z1277,(R Z5265 u120 120),Z1277,Z1277⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6530,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3261 127),Z7237,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4763 u72 72),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1412,(R Z5660 u120 120),Z1412,Z1412⟩,⟨(R u113 Z2537 113),Z6754,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7385 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4913 u76 76) u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1606,Z5991,Z1606,Z1606⟩,⟨(R Z2882 u40 40),Z6847,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3726,(R (R Z7529 u88 88) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4040 u72 72) u120 120),Z7663,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u86 Z1059 86),Z5101,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2128,(R Z6338 u116 116),Z2128,Z2128⟩,⟨(R u127 Z3154 127),(R Z7031 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4532,(R Z7813 u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 (R u10 Z1298 10) 26),Z5306,(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R Z2343 u111 111),Z6578,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3318,Z7257,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),(R Z4802 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1469,Z5733,Z1469,Z1469⟩,⟨(R u113 Z2577 113),Z6778,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,(R Z7421 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z864,(R Z4936 u76 76),Z864,Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6035,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2955 113),Z6904,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3773,(R (R Z7561 u88 88) u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4092 u76 76) u103 103),Z7693,(R u1 Z91 1)⟩,⟨Z1142,(R Z5165 u103 103),Z1142,Z1142⟩,⟨(R u44 (R u10 Z2149 10) 44),(R (R Z6393 u88 88) u118 118),(R u44 (R u10 Z2149 10) 44),(R u44 (R u10 Z2149 10) 44)⟩,⟨Z3202,Z7194,Z3202,Z3202⟩⟩,⟨⟨(R Z377 u40 40),Z4668,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1366,(R Z5456 u103 103),Z1366,Z1366⟩,⟨(R u112 Z2378 112),(R Z6667 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,(R Z7291 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z707,(R Z4844 u72 72),Z707,Z707⟩,⟨Z1497,(R Z5821 u103 103),Z1497,Z1497⟩,⟨Z2665,(R Z6805 u88 88),Z2665,Z2665⟩,⟨Z3620,(R (R Z7486 u116 116) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z960,(R Z4990 u76 76),Z960,Z960⟩,⟨Z1791,(R Z6094 u118 118),Z1791,Z1791⟩,⟨Z3008,(R Z6946 u88 88),Z3008,Z3008⟩,⟨Z3829,(R Z7586 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z158,(R Z4160 u103 103),(R (R Z7730 u116 116) u118 118),Z158⟩,⟨Z1190,Z5215,Z1190,Z1190⟩,⟨Z2189,Z6451,Z2189,Z2189⟩,⟨(R u63 Z3233 63),Z7215,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),(R (R Z4739 u72 72) u76 76),(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨(R u26 Z1396 26),Z5502,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2514 49),(R Z6717 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3455,Z7333,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4886 u72 72) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u86 Z1534 86),Z5954,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2750 u118 118),(R Z6826 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3668,(R Z7508 u88 88),Z3668,Z3668⟩⟩,⟨⟨Z979,(R (R (R Z5033 u76 76) u103 103) u120 120),Z979,Z979⟩,⟨(R Z1922 u102 102),Z6202,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3056 127),Z6971,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3866,Z7608,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R Z7620 u116 116),(R u1 Z5 1)⟩,⟨Z984,(R Z5040 u76 76),Z984,Z984⟩,⟨(R u38 Z1933 38),Z6219,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3068,Z6978,Z3068,Z3068⟩⟩,⟨⟨(R Z166 u36 36),Z4184,Z7742,(R Z166 u36 36)⟩,⟨Z1201,Z5245,Z1201,Z1201⟩,⟨(R (R Z2236 u108 108) u111 111),Z6470,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3241 63),Z7221,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z512,(R (R Z4746 u72 72) u76 76),Z512,Z512⟩,⟨Z1401,(R Z5605 u120 120),Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6722,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R Z7350 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),(R Z4893 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u86 Z1546 86),Z5967,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2806,Z6831,Z2806,Z2806⟩,⟨Z3682,(R Z7513 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3990 u72 72),Z7646,(R u65 Z28 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5070 u120 120),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2107,(R Z6282 u116 116),Z2107,Z2107⟩,⟨(R (R Z3122 u108 108) u116 116),Z7005,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4452,(R Z7774 u118 118),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),(R (R Z5289 u103 103) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,Z6539,Z2318,Z2318⟩,⟨(R u63 Z3268 63),Z7244,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4772 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1429,Z5692,Z1429,Z1429⟩,⟨(R u49 Z2543 49),Z6763,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,(R Z7396 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z787 79),(R Z4919 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1631,Z6006,Z1631,Z1631⟩,⟨(R u49 Z2920 49),(R Z6860 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3735,(R (R Z7536 u88 88) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4048 u72 72),(R Z7676 u118 118),(R u1 Z45 1)⟩,⟨(R u86 Z1108 86),Z5131,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2135,(R Z6358 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R Z7174 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4544 u120 120),(R Z7838 u118 118),(R u15 Z318 15)⟩,⟨(R u26 Z1303 26),Z5436,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2354,(R Z6594 u118 118),Z2354,Z2354⟩,⟨Z3325,Z7268,Z3325,Z3325⟩⟩,⟨⟨Z671,(R (R Z4810 u72 72) u120 120),Z671,Z671⟩,⟨Z1480,Z5741,Z1480,Z1480⟩,⟨(R u49 Z2598 49),(R Z6791 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R Z7441 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z914 u90 90),(R Z4959 u76 76),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6054,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2977,(R Z6914 u116 116),Z2977,Z2977⟩,⟨Z3797,(R (R Z7566 u88 88) u118 118),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4104 u76 76),Z7704,(R u65 Z116 65)⟩,⟨Z1168,(R Z5175 u120 120),Z1168,Z1168⟩,⟨(R u10 Z2155 10),Z6406,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3215,(R Z7202 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4692,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨(R u112 Z2390 112),(R Z6693 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,(R Z7309 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R Z718 u74 74),(R Z4852 u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1504,(R Z5837 u103 103),Z1504,Z1504⟩,⟨(R Z2672 u36 36),Z6812,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3639,(R Z7492 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z967,(R (R Z4999 u76 76) u120 120),Z967,Z967⟩,⟨(R u100 Z1848 100),Z6171,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z3016 u90 90),(R Z6951 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z3841,Z7593,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7629,(R u1 Z12 1)⟩,⟨Z988,(R Z5046 u76 76),Z988,Z988⟩,⟨(R u38 Z1943 38),(R Z6227 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u44 Z3085 44),Z6982,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4318,Z7747,(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1208 u22 22),Z5253,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2241 u111 111),Z6490,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3250 127),Z7226,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4751 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1405 26),(R Z5635 u120 120),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2529 113),(R Z6728 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,Z7354,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4902 u72 72) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2847 127),(R Z6837 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3688,(R (R Z7519 u88 88) u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4006 u72 72),Z7651,(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z5090,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2113,Z6291,Z2113,Z2113⟩,⟨(R u63 Z3128 63),Z7012,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z249,Z4472,(R Z7792 u118 118),Z249⟩,⟨(R u26 (R u10 Z1291 10) 26),Z5293,(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨Z2327,(R Z6558 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3291 127),Z7248,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4778 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5707,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2547 49),Z6768,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,(R Z7402 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4925 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1654 u88 88),(R Z6018 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2935,(R Z6878 u116 116),Z2935,Z2935⟩,⟨Z3741,(R (R Z7543 u88 88) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4069 u76 76),Z7684,(R u65 Z67 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5137,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u44 (R u10 Z2140 10) 44),(R Z6366 u88 88),(R u44 (R u10 Z2140 10) 44),(R u44 (R u10 Z2140 10) 44)⟩,⟨Z3195,Z7180,Z3195,Z3195⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4638 u103 103) u120 120),(R Z7842 u118 118),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 (R u10 Z1307 10) 26),Z5443,(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨(R u38 Z2365 38),(R Z6618 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3345,(R Z7280 u116 116),Z3345,Z3345⟩⟩,⟨⟨(R u10 Z682 10),(R Z4831 u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1490,Z5746,Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R Z6796 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7450 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z941,(R Z4964 u76 76),Z941,Z941⟩,⟨(R u100 Z1753 100),Z6067,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2986,Z6920,Z2986,Z2986⟩,⟨Z3811,Z7570,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,Z7711,(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),Z5185,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2170,Z6418,Z2170,Z2170⟩,⟨(R Z3224 u118 118),(R Z7206 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4724 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z5487 u103 103),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6703 u116 116) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R Z7316 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z723 u74 74),(R Z4857 u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u26 Z1512 26),(R Z5850 u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2707 49),Z6817,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,(R (R Z7499 u88 88) u118 118),Z3645,Z3645⟩⟩,⟨⟨Z972,(R Z5005 u76 76),Z972,Z972⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R u63 Z3025 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3854,Z7597,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7633,(R u65 Z20 65)⟩,⟨Z999,(R (R Z5055 u76 76) u120 120),Z999,Z999⟩,⟨(R Z1998 u40 40),(R Z6238 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u44 Z3091 44),Z6993,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4340 u103 103),(R Z7763 u116 116),(R u1 Z213 1)⟩,⟨Z1248,Z5261,Z1248,Z1248⟩,⟨(R u44 Z2258 44),Z6499,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3256 127),Z7230,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4757 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1409 26),Z5652,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2534 113),Z6751,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R Z7367 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4908 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5986,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2872,Z6844,Z2872,Z2872⟩,⟨Z3704,(R Z7523 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4032 u72 72),(R Z7658 u118 118),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u86 Z1053 86),Z5097,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2121,Z6310,Z2121,Z2121⟩,⟨(R u127 Z3151 127),Z7023,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4512,(R Z7805 u116 116),(R Z268 u22 22)⟩,⟨(R u26 Z1295 26),Z5298,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2331,Z6566,Z2331,Z2331⟩,⟨(R u127 Z3297 127),(R Z7254 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4783 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1447,(R Z5730 u103 103),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z6775,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,Z7413,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4932 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1659,Z6026,Z1659,Z1659⟩,⟨(R u113 Z2947 113),(R Z6883 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3765,(R (R Z7554 u88 88) u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z88,(R Z4076 u76 76),Z7688,Z88⟩,⟨Z1129,(R Z5145 u120 120),Z1129,Z1129⟩,⟨(R u10 Z2146 10),(R Z6386 u88 88),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3199,(R Z7188 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z374,Z4652,(R (R Z7852 u116 116) u118 118),Z374⟩,⟨Z1343,(R Z5451 u120 120),Z1343,Z1343⟩,⟨(R Z2371 u48 48),Z6627,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3355,(R Z7288 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z695,(R Z4837 u72 72),Z695,Z695⟩,⟨Z1494,(R Z5817 u103 103),Z1494,Z1494⟩,⟨(R Z2645 u116 116),(R Z6802 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3617,Z7467,Z3617,Z3617⟩⟩,⟨⟨Z951,(R Z4985 u76 76),Z951,Z951⟩,⟨(R Z1787 u36 36),Z6087,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3002,(R Z6930 u118 118),Z3002,Z3002⟩,⟨Z3826,Z7578,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z139,Z4146,(R Z7727 u116 116),Z139⟩,⟨Z1187,Z5210,Z1187,Z1187⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6442 u118 118),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R Z3228 u118 118),(R (R Z7212 u88 88) u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4734 u72 72) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5496 u120 120),Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R Z6711 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,Z7322,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u86 Z1528 86),Z5862,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2743 113),Z6821,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,(R Z7503 u88 88),Z3661,Z3661⟩⟩,⟨⟨Z976,(R Z5010 u76 76),Z976,Z976⟩,⟨(R (R Z1918 u102 102) u103 103),Z6195,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u127 Z3049 127),Z6962,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3861,(R Z7603 u118 118),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3976 u72 72) u76 76),(R Z7641 u118 118),(R u65 Z24 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5062,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2083,Z6254,Z2083,Z2083⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6999 u118 118),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4358 u120 120),(R Z7767 u116 116),(R u65 Z227 65)⟩,⟨Z1280,Z5266,Z1280,Z1280⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6531,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7238,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4765 u72 72) u120 120),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1413,Z5661,Z1413,Z1413⟩,⟨(R u113 Z2538 113),Z6756,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,(R Z7386 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),(R Z4914 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1627,Z5994,Z1627,Z1627⟩,⟨(R Z2883 u40 40),Z6852,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3729,(R Z7530 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4044 u72 72),(R Z7664 u116 116),(R u1 Z41 1)⟩,⟨Z1063,Z5120,Z1063,Z1063⟩,⟨Z2130,(R Z6342 u118 118),Z2130,Z2130⟩,⟨(R u127 Z3162 127),(R Z7032 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z300,Z4534,(R (R Z7815 u116 116) u118 118),Z300⟩,⟨(R u26 Z1299 26),(R Z5310 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2344 u111 111),Z6579,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3319,(R Z7262 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4805 u72 72) u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R Z5735 u120 120),Z1470,Z1470⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6779 u88 88),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3577,Z7422,Z3577,Z3577⟩⟩,⟨⟨(R Z887 u22 22),(R Z4953 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6038,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2956 113),Z6907,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,(R (R Z7562 u88 88) u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4096 u76 76),(R Z7694 u116 116),(R u1 Z92 1)⟩,⟨Z1153,(R Z5167 u103 103),Z1153,Z1153⟩,⟨(R u44 Z2150 44),(R (R Z6394 u88 88) u118 118),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3203,Z7196,Z3203,Z3203⟩⟩,⟨⟨(R Z378 u40 40),Z4672,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨Z2380,Z6670,Z2380,Z2380⟩,⟨Z3373,(R Z7292 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z711,(R (R Z4846 u72 72) u120 120),Z711,Z711⟩,⟨Z1499,(R Z5822 u103 103),Z1499,Z1499⟩,⟨(R Z2668 u36 36),Z6807,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3632,(R Z7488 u118 118),Z3632,Z3632⟩⟩,⟨⟨Z961,(R Z4991 u76 76),Z961,Z961⟩,⟨(R u100 Z1799 100),(R Z6095 u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3012,(R Z6947 u88 88),Z3012,Z3012⟩,⟨Z3830,Z7587,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z162,Z4164,(R Z7731 u116 116),Z162⟩,⟨Z1191,Z5217,Z1191,Z1191⟩,⟨(R u44 Z2191 44),Z6454,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3234 63),Z7216,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u10 Z472 10),(R (R Z4740 u72 72) u76 76),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u26 Z1397 26),(R Z5506 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2515 49),Z6718,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,(R Z7340 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),(R Z4887 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u86 Z1535 86),Z5955,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2755,(R Z6827 u118 118),Z2755,Z2755⟩,⟨Z3672,(R (R Z7509 u88 88) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z980,(R (R Z5034 u76 76) u103 103),Z980,Z980⟩,⟨(R u38 Z1929 38),Z6203,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z3057 127),Z6972,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3868,(R Z7609 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,Z7622,(R u1 Z8 1)⟩,⟨Z985,(R Z5041 u76 76),Z985,Z985⟩,⟨(R u38 Z1934 38),(R Z6222 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3071,(R Z6979 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z167 u36 36),Z4188,Z7744,(R Z167 u36 36)⟩,⟨Z1202,Z5247,Z1202,Z1202⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6482 u116 116),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3247 63),Z7223,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,Z5606,Z1402,Z1402⟩,⟨(R u113 Z2526 113),Z6723,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R Z7351 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z744 79),(R Z4896 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1549 u90 90),Z5970,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 Z2814 63),Z6833,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3683,(R Z7514 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3991 u72 72),Z7648,(R u65 Z29 65)⟩,⟨Z1023,Z5071,Z1023,Z1023⟩,⟨Z2108,(R Z6283 u116 116),Z2108,Z2108⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7006 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4460 u120 120),Z7783,(R u65 Z239 65)⟩,⟨Z1287,(R Z5290 u103 103),Z1287,Z1287⟩,⟨Z2319,Z6547,Z2319,Z2319⟩,⟨(R u63 Z3269 63),(R Z7245 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4773 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1438,(R Z5699 u120 120),Z1438,Z1438⟩,⟨(R u49 Z2544 49),Z6764,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3525,(R Z7397 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4920 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1644,Z6007,Z1644,Z1644⟩,⟨(R u49 Z2921 49),(R Z6861 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3737,(R (R Z7537 u88 88) u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u76 76),Z7677,(R u65 Z62 65)⟩,⟨(R u86 Z1110 86),Z5132,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2136,(R Z6361 u88 88),Z2136,Z2136⟩,⟨Z3175,Z7176,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),Z4550,Z7839,(R u15 Z320 15)⟩,⟨(R u26 (R u10 Z1304 10) 26),(R Z5440 u120 120),(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R u38 Z2356 38),(R Z6595 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3326,(R Z7269 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u10 Z676 10),(R Z4811 u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1481,Z5742,Z1481,Z1481⟩,⟨(R u49 Z2609 49),(R Z6793 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3593,(R Z7442 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z917,(R Z4960 u76 76),Z917,Z917⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R u26 Z2978 26),(R Z6915 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3799,Z7567,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4112 u76 76) u120 120),Z7708,(R u65 Z117 65)⟩,⟨Z1171,Z5176,Z1171,Z1171⟩,⟨(R u10 Z2156 10),Z6410,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3216,(R Z7203 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R Z4698 u120 120),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1377,Z5463,Z1377,Z1377⟩,⟨(R Z2399 u102 102),(R Z6695 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3395,(R Z7310 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z719 u74 74),(R Z4853 u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u26 Z1506 26),(R Z5840 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2673 u36 36),Z6814,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3641,(R Z7495 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z969,(R Z5000 u76 76),Z969,Z969⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6174,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z3017 u90 90),(R Z6953 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨Z3842,(R Z7594 u116 116),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R (R Z7630 u116 116) u118 118),(R u1 Z15 1)⟩,⟨Z989,(R Z5049 u76 76),Z989,Z989⟩,⟨(R u38 Z1944 38),Z6230,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3086,Z6984,Z3086,Z3086⟩⟩,⟨⟨Z194,Z4320,Z7755,Z194⟩,⟨Z1235,(R Z5255 u120 120),Z1235,Z1235⟩,⟨(R u44 Z2245 44),Z6494,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3252 127),Z7227,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4753 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1406 26),Z5636,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2530 113),(R Z6729 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z7359 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z749 79),(R Z4903 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5978,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2850 127),Z6838,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,(R (R Z7520 u88 88) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u72 72),Z7652,(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),Z5091,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2115,Z6298,Z2115,Z2115⟩,⟨(R u63 Z3137 63),(R Z7013 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u38 Z256 38),Z4488,(R (R Z7794 u116 116) u118 118),(R u38 Z256 38)⟩,⟨(R u26 Z1292 26),(R Z5295 u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2328,(R Z6559 u116 116),Z2328,Z2328⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7249,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4779 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5725 u103 103),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2548 49),Z6769,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,(R (R Z7408 u88 88) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4926 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1655,(R Z6019 u116 116),Z1655,Z1655⟩,⟨(R u113 Z2940 113),(R Z6879 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3742,(R (R Z7544 u88 88) u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4071 u76 76),(R (R Z7685 u116 116) u118 118),(R u65 Z68 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5140 u103 103),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u10 Z2143 10),(R Z6367 u88 88),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3196,Z7184,Z3196,Z3196⟩⟩,⟨⟨Z359,(R (R Z4640 u103 103) u120 120),(R (R Z7849 u116 116) u118 118),Z359⟩,⟨(R u26 (R u10 Z1308 10) 26),(R Z5446 u103 103),(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨(R u38 Z2366 38),(R Z6619 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3351,(R Z7281 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u10 Z688 10),(R Z4833 u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1491,(R Z5750 u120 120),Z1491,Z1491⟩,⟨(R u113 Z2634 113),(R Z6797 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7451 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z948,(R Z4965 u76 76),Z948,Z948⟩,⟨(R Z1763 u102 102),Z6069,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2992,Z6923,Z2992,Z2992⟩,⟨Z3813,Z7574,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R Z7720 u116 116),(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),(R Z5190 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2179,Z6426,Z2179,Z2179⟩,⟨(R Z3225 u118 118),(R Z7207 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4726 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R Z5491 u120 120),Z1389,Z1389⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z6706 u116 116),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3413,(R (R Z7317 u88 88) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z726 15),(R Z4858 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 Z1513 26),(R Z5851 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2719 49),Z6818,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,(R Z7500 u88 88),Z3647,Z3647⟩⟩,⟨⟨Z973,(R Z5006 u76 76),Z973,Z973⟩,⟨(R u38 Z1873 38),Z6186,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z3031 63),(R Z6958 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3858,Z7599,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7635,(R u65 Z21 65)⟩,⟨Z1004,(R Z5056 u76 76),Z1004,Z1004⟩,⟨(R Z1999 u40 40),Z6242,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3093,Z6995,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z221 65),Z4346,(R Z7764 u118 118),(R u65 Z221 65)⟩,⟨Z1273,Z5262,Z1273,Z1273⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6522 u116 116),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3257 127),(R Z7235 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4760 u72 72) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1410 26),Z5656,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2535 113),Z6752,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7368 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z758,(R Z4909 u76 76),Z758,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5987,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2877,(R Z6845 u116 116),Z2877,Z2877⟩,⟨Z3706,(R Z7527 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4038 u72 72) u120 120),Z7659,(R u1 Z38 1)⟩,⟨(R u86 Z1057 86),(R Z5099 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2122,Z6311,Z2122,Z2122⟩,⟨(R u127 Z3152 127),(R Z7024 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4524 u103 103),(R Z7806 u118 118),(R u86 Z281 86)⟩,⟨(R u26 (R u10 Z1296 10) 26),(R Z5300 u120 120),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨Z2340,Z6567,Z2340,Z2340⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7255 u118 118),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4800 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1452,(R Z5731 u103 103),Z1452,Z1452⟩,⟨(R u113 Z2575 113),(R Z6776 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,Z7414,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4934 u76 76) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6027,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2952 113),Z6901,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3767,(R (R Z7555 u88 88) u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4077 u76 76),Z7689,(R u1 Z89 1)⟩,⟨Z1130,Z5146,Z1130,Z1130⟩,⟨(R u44 Z2147 44),(R (R Z6390 u88 88) u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3200,Z7189,Z3200,Z3200⟩⟩,⟨⟨(R Z375 u40 40),Z4656,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1363,Z5452,Z1363,Z1363⟩,⟨(R u112 Z2375 112),(R Z6662 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,Z7289,Z3357,Z3357⟩⟩,⟨⟨Z705,(R Z4838 u72 72),Z705,Z705⟩,⟨Z1495,(R Z5818 u103 103),Z1495,Z1495⟩,⟨Z2656,(R (R Z6803 u88 88) u116 116),Z2656,Z2656⟩,⟨Z3618,(R Z7477 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z952,(R (R Z4988 u76 76) u120 120),Z952,Z952⟩,⟨(R Z1788 u36 36),(R Z6090 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3003,Z6937,Z3003,Z3003⟩,⟨Z3827,Z7579,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,Z4148,(R Z7728 u118 118),Z141⟩,⟨Z1188,Z5211,Z1188,Z1188⟩,⟨(R (R Z2186 u74 74) u108 108),Z6446,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R Z3229 u118 118),(R (R Z7213 u88 88) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4736 u72 72) u76 76),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1394,(R Z5500 u120 120),Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z6714,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,Z7323,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4882 u72 72) u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1529,(R Z5866 u120 120),Z1529,Z1529⟩,⟨(R u113 Z2744 113),Z6823,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,(R Z7504 u88 88),Z3665,Z3665⟩⟩,⟨⟨Z977,(R Z5011 u76 76),Z977,Z977⟩,⟨(R (R Z1919 u102 102) u103 103),Z6198,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u127 Z3050 127),(R Z6968 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3862,Z7604,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u72 72),Z7642,(R u65 Z25 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5065 u103 103),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2084,Z6255,Z2084,Z2084⟩,⟨(R Z3119 u116 116),Z7000,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4362,(R Z7768 u118 118),(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),Z5267,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6534,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3264,Z7239,Z3264,Z3264⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R Z4766 u72 72),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1414,Z5662,Z1414,Z1414⟩,⟨(R u113 Z2540 113),Z6760,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R Z7392 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z763 15),(R Z4915 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1628,Z5995,Z1628,Z1628⟩,⟨(R Z2884 u40 40),(R Z6853 u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3730,(R Z7531 u88 88),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4045 u72 72),(R Z7665 u118 118),(R u1 Z42 1)⟩,⟨Z1065,(R Z5124 u120 120),Z1065,Z1065⟩,⟨Z2131,Z6346,Z2131,Z2131⟩,⟨(R u127 Z3163 127),(R (R Z7034 u116 116) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4536,(R Z7816 u116 116),(R u15 Z308 15)⟩,⟨(R u26 (R u10 Z1300 10) 26),(R Z5311 u120 120),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨(R Z2345 u111 111),Z6587,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3320,(R Z7263 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z4806 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,Z5736,Z1471,Z1471⟩,⟨Z2594,Z6780,Z2594,Z2594⟩,⟨Z3578,Z7424,Z3578,Z3578⟩⟩,⟨⟨(R u86 Z902 86),(R Z4954 u76 76),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2958 113),Z6908,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3793,(R Z7563 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4097 u76 76),(R Z7695 u118 118),(R u1 Z104 1)⟩,⟨Z1154,(R (R Z5169 u103 103) u120 120),Z1154,Z1154⟩,⟨(R u44 (R u10 Z2151 10) 44),(R Z6398 u88 88),(R u44 (R u10 Z2151 10) 44),(R u44 (R u10 Z2151 10) 44)⟩,⟨Z3209,Z7198,Z3209,Z3209⟩⟩,⟨⟨(R Z379 u40 40),Z4676,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1370,Z5458,Z1370,Z1370⟩,⟨Z2381,Z6671,Z2381,Z2381⟩,⟨Z3375,Z7297,Z3375,Z3375⟩⟩,⟨⟨Z712,(R Z4847 u72 72),Z712,Z712⟩,⟨Z1500,(R (R Z5829 u103 103) u120 120),Z1500,Z1500⟩,⟨Z2669,Z6808,Z2669,Z2669⟩,⟨Z3633,(R Z7489 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z964,(R Z4995 u76 76),Z964,Z964⟩,⟨(R u100 Z1800 100),Z6098,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z3013 u90 90),(R Z6948 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3831,Z7588,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4168,(R Z7732 u118 118),(R Z163 u36 36)⟩,⟨Z1192,(R Z5219 u120 120),Z1192,Z1192⟩,⟨Z2229,Z6455,Z2229,Z2229⟩,⟨(R u63 Z3237 63),Z7217,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨(R u26 Z1398 26),(R Z5507 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2517 49),Z6719,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3458,(R Z7341 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z738 15),(R Z4888 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u86 Z1540 86),Z5962,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2764,Z6828,Z2764,Z2764⟩,⟨Z3675,(R (R Z7510 u88 88) u118 118),Z3675,Z3675⟩⟩,⟨⟨Z981,(R (R Z5035 u76 76) u103 103),Z981,Z981⟩,⟨(R u38 Z1930 38),Z6210,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3061 127),Z6973,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3873,(R Z7610 u118 118),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R Z7627 u116 116),(R u1 Z9 1)⟩,⟨Z986,(R (R Z5044 u76 76) u120 120),Z986,Z986⟩,⟨(R u38 Z1941 38),(R Z6223 u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3073,(R Z6980 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u100 Z177 100),Z4194,(R Z7745 u116 116),(R u100 Z177 100)⟩,⟨(R Z1204 u22 22),(R Z5250 u103 103),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6483 u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3248 127),(R Z7224 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4749 u72 72) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,Z5607,Z1403,Z1403⟩,⟨(R u113 Z2527 113),Z6725,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z7352,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z745 79),(R Z4897 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1553,Z5971,Z1553,Z1553⟩,⟨(R u63 Z2815 63),Z6835,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3684,(R Z7516 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3992 u72 72),(R Z7649 u116 116),(R u65 Z30 65)⟩,⟨Z1037,Z5072,Z1037,Z1037⟩,⟨Z2110,(R Z6286 u118 118),Z2110,Z2110⟩,⟨Z3124,(R Z7007 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z244,Z4464,(R Z7784 u116 116),Z244⟩,⟨(R u26 Z1289 26),(R Z5291 u103 103),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2321,Z6555,Z2321,Z2321⟩,⟨(R u63 Z3271 63),(R Z7246 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4776 u72 72) u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5700,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2545 49),(R Z6765 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R Z7398 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4922 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1645,Z6014,Z1645,Z1645⟩,⟨(R u49 Z2930 49),Z6870,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3738,(R Z7538 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4061 u76 76),(R Z7682 u116 116),(R u65 Z64 65)⟩,⟨(R u86 Z1119 86),(R Z5135 u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u44 Z2138 44),(R Z6362 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3177,Z7177,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),Z4552,(R (R Z7840 u116 116) u118 118),(R u79 Z340 79)⟩,⟨(R u26 (R u10 Z1305 10) 26),Z5441,(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨(R u38 Z2357 38),Z6598,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3327,(R Z7270 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u10 Z677 10),(R Z4812 u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1482,(R Z5744 u120 120),Z1482,Z1482⟩,⟨(R u49 Z2610 49),(R Z6794 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7444,Z3595,Z3595⟩⟩,⟨⟨Z938,(R Z4961 u76 76),Z938,Z938⟩,⟨(R Z1736 u36 36),Z6063,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u26 Z2981 26),Z6916,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3800,Z7568,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4116 u76 76),(R Z7709 u116 116),(R u65 Z118 65)⟩,⟨Z1174,Z5177,Z1174,Z1174⟩,⟨Z2167,Z6414,Z2167,Z2167⟩,⟨Z3219,(R Z7204 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4700 u120 120),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1381,(R Z5481 u103 103),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6699,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R Z7311 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u74 74),(R Z4854 u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u26 Z1507 26),Z5842,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2700,(R Z6815 u116 116),Z2700,Z2700⟩,⟨Z3642,(R Z7497 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z970,(R Z5001 u76 76),Z970,Z970⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6177 u88 88),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z3018,(R Z6955 u88 88),Z3018,Z3018⟩,⟨Z3843,(R Z7595 u118 118),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7631 u116 116),(R u1 Z18 1)⟩,⟨Z990,(R Z5050 u76 76),Z990,Z990⟩,⟨(R (R u38 Z1948 38) u40 40),Z6231,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u44 Z3087 44),(R Z6989 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z200 1),Z4322,(R Z7757 u118 118),(R u1 Z200 1)⟩,⟨(R u26 Z1236 26),Z5256,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2246 44),Z6495,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3253 127),Z7228,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4755 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1407 26),(R Z5650 u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2531 113),Z6748,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z7360 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R Z4904 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5982,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6840,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3699,(R Z7521 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4020 u72 72) u103 103),Z7656,Z35⟩,⟨(R u86 Z1051 86),(R Z5094 u103 103),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2116,Z6302,Z2116,Z2116⟩,⟨(R u63 Z3138 63),(R Z7014 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z258,(R Z4502 u120 120),(R Z7795 u116 116),Z258⟩,⟨(R u26 Z1293 26),Z5296,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2329,(R Z6562 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3294 127),Z7251,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4781 u72 72) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1445 u76 76),(R Z5727 u103 103),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2549 49),Z6771,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3551,(R (R Z7409 u88 88) u118 118),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4929 u76 76) u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1656 u88 88),(R Z6022 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2943 113),(R (R Z6881 u116 116) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,(R Z7545 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4072 u76 76),(R Z7686 u116 116),(R u65 Z71 65)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5141,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2144,(R Z6370 u88 88),Z2144,Z2144⟩,⟨Z3197,(R Z7185 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z365,(R Z4646 u103 103),(R Z7850 u116 116),Z365⟩,⟨(R u26 Z1310 26),Z5447,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2367,(R Z6622 u118 118),Z2367,Z2367⟩,⟨Z3352,Z7282,Z3352,Z3352⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4835 u72 72) u120 120),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1492,(R Z5751 u120 120),Z1492,Z1492⟩,⟨(R u113 Z2635 113),(R Z6798 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7458 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z949,(R Z4980 u76 76),Z949,Z949⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨Z2994,Z6926,Z2994,Z2994⟩,⟨Z3814,(R Z7576 u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R Z7721 u118 118),(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),(R Z5191 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2183 u108 108),Z6434,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3226,(R Z7209 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z449 65),Z4732,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5492,Z1390,Z1390⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6707 u116 116),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3417,(R (R Z7318 u88 88) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4876 u72 72) u103 103),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1516,Z5852,Z1516,Z1516⟩,⟨(R u113 Z2738 113),Z6819,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,(R Z7501 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z974,(R Z5007 u76 76),Z974,Z974⟩,⟨Z1897,Z6190,Z1897,Z1897⟩,⟨(R u63 Z3037 63),Z6959,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3859,Z7601,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z7639,(R u65 Z22 65)⟩,⟨Z1010,Z5058,Z1010,Z1010⟩,⟨(R Z2001 u40 40),Z6246,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3101,Z6997,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z225 65),Z4350,Z7765,(R u65 Z225 65)⟩,⟨Z1274,Z5263,Z1274,Z1274⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6523 u116 116),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3259 127),(R Z7236 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z4761 u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1411,Z5658,Z1411,Z1411⟩,⟨(R u113 Z2536 113),Z6753,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7374 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z759 15),(R Z4910 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5990,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2880 u40 40),(R Z6846 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3725,(R (R Z7528 u88 88) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4039 u72 72) u120 120),Z7661,(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),Z5100,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2125,Z6314,Z2125,Z2125⟩,⟨(R u127 Z3153 127),(R Z7025 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4528,(R Z7812 u116 116),(R u86 Z290 86)⟩,⟨(R u26 Z1297 26),(R Z5304 u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2342 u111 111),Z6571,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3317,Z7256,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),(R Z4801 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,Z5732,Z1465,Z1465⟩,⟨(R u113 Z2576 113),(R Z6777 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3574,Z7415,Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4935 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6034,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2953 113),(R Z6903 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3771,(R Z7556 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4080 u76 76),Z7691,(R u1 Z90 1)⟩,⟨Z1135,Z5147,Z1135,Z1135⟩,⟨(R u44 Z2148 44),(R (R Z6391 u88 88) u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3201,Z7193,Z3201,Z3201⟩⟩,⟨⟨(R Z376 u40 40),(R Z4664 u120 120),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1364,Z5453,Z1364,Z1364⟩,⟨(R u112 Z2377 112),(R Z6663 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,(R (R Z7290 u116 116) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z706,(R Z4842 u72 72),Z706,Z706⟩,⟨Z1496,(R (R Z5820 u103 103) u120 120),Z1496,Z1496⟩,⟨Z2658,(R (R Z6804 u88 88) u118 118),Z2658,Z2658⟩,⟨Z3619,(R Z7484 u118 118),Z3619,Z3619⟩⟩,⟨⟨Z953,(R Z4989 u76 76),Z953,Z953⟩,⟨(R Z1789 u36 36),(R Z6091 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3005,(R Z6944 u118 118),Z3005,Z3005⟩,⟨Z3828,(R Z7585 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z146,(R Z4158 u103 103),Z7729,Z146⟩,⟨Z1189,(R Z5214 u103 103),Z1189,Z1189⟩,⟨(R (R Z2188 u74 74) u108 108),Z6450,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u63 Z3232 63),(R Z7214 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u26 (R u10 Z465 10) 26),(R (R Z4738 u72 72) u76 76),(R u26 (R u10 Z465 10) 26),(R u26 (R u10 Z465 10) 26)⟩,⟨(R u26 Z1395 26),Z5501,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2511 49),Z6715,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,Z7331,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z734 15),(R Z4883 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1530,(R Z5872 u120 120),Z1530,Z1530⟩,⟨(R u113 Z2745 113),Z6825,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,(R Z7506 u88 88),Z3666,Z3666⟩⟩,⟨⟨Z978,(R (R Z5029 u76 76) u103 103),Z978,Z978⟩,⟨(R (R Z1920 u102 102) u103 103),Z6199,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u127 Z3051 127),Z6970,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3864,Z7606,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3979 u72 72),Z7643,(R u65 Z26 65)⟩,⟨(R Z1020 u116 116),Z5066,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2104,Z6258,Z2104,Z2104⟩,⟨(R Z3120 u108 108),Z7001,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z4366,Z7772,(R u65 Z233 65)⟩,⟨(R Z1283 u90 90),(R Z5285 u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z6535,Z2295,Z2295⟩,⟨(R u63 Z3265 63),Z7240,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4767 u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1425,(R Z5690 u120 120),Z1425,Z1425⟩,⟨Z2541,(R Z6761 u116 116),Z2541,Z2541⟩,⟨Z3517,(R Z7393 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z764 15),(R Z4916 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1629,Z5998,Z1629,Z1629⟩,⟨(R Z2885 u40 40),(R Z6854 u118 118),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3732,(R Z7533 u88 88),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4046 u72 72),Z7666,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1075,Z5125,Z1075,Z1075⟩,⟨Z2133,(R Z6350 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3164 127),(R Z7035 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4542 u120 120),(R Z7817 u118 118),(R u15 Z309 15)⟩,⟨(R u26 Z1301 26),Z5312,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2347 u111 111),(R Z6590 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3322,Z7264,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z660 79),(R Z4807 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,Z5737,Z1478,Z1478⟩,⟨(R u49 Z2595 49),Z6781,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3579,Z7426,Z3579,Z3579⟩⟩,⟨⟨(R u86 Z903 86),(R Z4955 u76 76),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2961,Z6909,Z2961,Z2961⟩,⟨Z3794,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z113,(R Z4098 u76 76),Z7696,Z113⟩,⟨Z1155,(R Z5171 u103 103),Z1155,Z1155⟩,⟨(R u44 (R u10 Z2152 10) 44),(R Z6399 u88 88),(R u44 (R u10 Z2152 10) 44),(R u44 (R u10 Z2152 10) 44)⟩,⟨Z3210,(R Z7200 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z406,(R Z4684 u120 120),Z406,Z406⟩,⟨Z1371,Z5459,Z1371,Z1371⟩,⟨(R u112 Z2386 112),(R Z6690 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3376,(R Z7305 u118 118),Z3376,Z3376⟩⟩,⟨⟨Z713,(R Z4848 u72 72),Z713,Z713⟩,⟨(R u26 Z1501 26),(R Z5831 u103 103),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2670 u36 36),Z6809,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,(R Z7490 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z965,(R Z4996 u76 76),Z965,Z965⟩,⟨(R Z1817 u103 103),Z6099,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z3014 u90 90),(R Z6949 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3832,Z7589,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4172,Z7733,(R Z164 u36 36)⟩,⟨Z1199,Z5221,Z1199,Z1199⟩,⟨Z2230,Z6458,Z2230,Z2230⟩,⟨(R u63 Z3238 63),Z7218,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),(R (R Z4744 u72 72) u76 76),(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨Z1399,Z5508,Z1399,Z1399⟩,⟨(R u49 Z2522 49),Z6720,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3460,Z7343,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4891 u72 72) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u86 Z1541 86),Z5963,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u38 Z2767 38),Z6829,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3677,(R Z7511 u88 88),Z3677,Z3677⟩⟩,⟨⟨Z982,(R Z5036 u76 76),Z982,Z982⟩,⟨(R u38 Z1931 38),Z6211,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3062 127),Z6974,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3874,Z7611,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32306 ok32306)
