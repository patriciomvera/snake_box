import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s28078 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178845) (lf 8117504244514963456060) (lf 90117)) (node (lf 1368103) (lf 8043744265628499492880) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1008926169741606988) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 828737105206640648) (lf 15906726091) (lf 15906726091))) (node (node (lf 756683911430455428) (lf 13086654488) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129754989936780) (lf 981901273039798296) (lf 129754989936780) (lf 129754989936780)) (node (lf 62127843434513) (lf 81370236190740) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 7748515293456293724172) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817677) (lf 864793393975787578) (lf 114909770817677) (lf 114909770817677)) (node (lf 100617327796375) (lf 1008901980485484590) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 990896933328093234) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105583) (lf 936839987327270950) (lf 2105583) (lf 2105583))) (node (node (lf 12684845205) (lf 837748699420622864) (lf 12684845205) (lf 12684845205)) (node (lf 1564855) (lf 1135026961187029044) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 1062972121565462608) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 945870276460675120) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3342701) (lf 936856481612562500) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1080956277062172696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921869) (lf 9298167936022699835476) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 891787499989942280) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 138551552344088) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 7600842277067709333544) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329751184) (lf 1062972117538930708) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880247) (lf 1062926485121990668) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 981890282822516800) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 927837185985052718) (lf 35737953443865) (lf 35737953443865)) (node (lf 794649) (lf 990896933999181884) (lf 794649) (lf 794649)) (node (lf 8658067553) (lf 8117504232420335550502) (lf 8658067553) (lf 8658067553))) (node (node (lf 990895282853200020) (lf 8855193839290336739344) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 614467) (lf 8265006138411358617658) (lf 614467) (lf 614467)) (node (lf 942181) (lf 7231754255613330292744) (lf 942181) (lf 942181)) (node (lf 3195187) (lf 7674692309255023198258) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 8707809069770579001418) (lf 9463472261)) (node (lf 7046766601) (lf 131948911951896) (lf 7046766601) (lf 7046766601)) (node (lf 59929625468941) (lf 882780300131205128) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 666609717644263436) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155205) (lf 837765199141748782) (lf 1155205) (lf 1155205)) (node (lf 32439284424723) (lf 7084387486198430908456) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410819158163) (lf 860290894329774122) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315707) (lf 8707664924895688933396) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645284720644) (lf 138549404860492) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916399648923) (lf 100060658843700) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 1004423676336767044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 828760191729549360) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 954842291477315600) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 981890277923455040) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925283) (lf 747672308155727880) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 1062947375842918450) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 89619861962768) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966965346314) (lf 981890277923356696) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131405532717199) (lf 860290892316508172) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419347153) (lf 7231952416195958210572) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1187857) (lf 105564055535668) (lf 1187857) (lf 1187857)) (node (lf 4094107701) (lf 8043735271623384268840) (lf 4094107701) (lf 4094107701)) (node (lf 6241820693) (lf 108864469516336) (lf 6241820693) (lf 6241820693)) (node (lf 17249050861) (lf 7748515297854340235284) (lf 17249050861) (lf 17249050861))) (node (node (lf 3825410069) (lf 1080981569252753494) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311925) (lf 119852807847988) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441861196) (lf 1062972120894373958) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3522833) (lf 1062952873400696880) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 8855301925681393827856) (lf 6509830161) (lf 6509830161)) (node (lf 581641) (lf 9298167925027583557696) (lf 581641) (lf 581641)) (node (lf 6912794663) (lf 891787497708060680) (lf 6912794663) (lf 6912794663)) (node (lf 3408207) (lf 8707800052675719594040) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 8707854098070271393852) (lf 155655)) (node (lf 10846928735012546469894) (lf 9298140877041540218896) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 99740291233316286277107722) (lf 1135030259721961548) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 7674692286165279014920) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 107215269134360) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 981902372551442456) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 882786897200971796) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980533461) (lf 7674737324360576057356) (lf 16980533461) (lf 16980533461))) (node (node (lf 936828446616682632) (lf 954870335869190202) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 819750794793762862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1062954527366152242) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056431) (lf 801732000116785190) (lf 2056431) (lf 2056431))) (node (node (lf 10805747853) (lf 963849490866044944) (lf 10805747853) (lf 10805747853)) (node (lf 96716463925156082222497824) (lf 837769591349788726) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1827023) (lf 1062972121699680338) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 990907372917112880) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3482023) (lf 990899677141106756) (lf 1597587)) (node (lf 3825541159) (lf 954858784151683096) (lf 3825541159) (lf 3825541159)) (node (lf 59929625469003) (lf 8855446079352376918102) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399416036) (lf 8117504215927661133832) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1206973497100812292) (lf 864783498371137576) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62126769446959) (lf 8855220874082240544808) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430928) (lf 1004400584578973734) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023609) (lf 801722100888240148) (lf 2023609) (lf 2023609))) (node (node (lf 14161436819) (lf 1080969474624847936) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 1135002771931103278) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978123) (lf 891820484734795844) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657838145) (lf 846770192460939306) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 6862972500923845558288) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 981886979388571706) (lf 1663171) (lf 1663171)) (node (lf 13060808272824844976194) (lf 630578721601978376) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3408183) (lf 7674728338052042227762) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 990906274210873424) (lf 13221601413)) (node (lf 101716168335497) (lf 1008906378532012056) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465414) (lf 1004413776705437704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913457) (lf 828739301008605196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301739535) (lf 927837191689322542) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 7822284270745919422504) (lf 133603213631667) (lf 133603213631667)) (node (lf 8043744303020015894674) (lf 1004418177033715754) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298289549712696230074) (lf 7674674278363839266836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 1008919577168183374) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1135007169977434164) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1062957277017636932) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 97863514603568) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 7084369458605781860368) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 8265069192104676802624) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315726437) (lf 7231871349203642138632) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 7305793459875714990136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 963859940119330832) (lf 22541129293831) (lf 22541129293831)) (node (lf 12550758539) (lf 113254932774936) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 1004411577950584844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837136) (lf 828739304229896204) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 44533509398537) (lf 123156241842228) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 8265105207707556298792) (lf 1499191) (lf 1499191)) (node (lf 14832804051) (lf 114362027737136) (lf 14832804051) (lf 14832804051)) (node (lf 16980484285) (lf 891794097059708948) (lf 16980484285) (lf 16980484285))) (node (node (lf 3959644171) (lf 1008926174237950042) (lf 3959644171) (lf 3959644171)) (node (lf 16980091067) (lf 981897974504865844) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766869) (lf 990902975072010314) (lf 139103053766869) (lf 139103053766869)) (node (lf 3424537) (lf 945863679390810160) (lf 3424537) (lf 3424537))) (node (node (lf 1843361) (lf 963849490866470928) (lf 1843361) (lf 1843361)) (node (lf 5436383241) (lf 981897974504865868) (lf 5436383241) (lf 5436383241)) (node (lf 16577781927) (lf 74773770403848) (lf 16577781927) (lf 16577781927)) (node (lf 3539279) (lf 7453367414664683094076) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 891820485338775620) (lf 1138821)) (node (lf 96218610196615) (lf 783718697226534936) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 8265123242996786741326) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 8707709954294892953608) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 116561319460888) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 1008926169741606936) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 909832138022010900) (lf 6510223377) (lf 6510223377)) (node (lf 138554707312852) (lf 909804097522712588) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 8264979110216524578862) (lf 31339772813353) (lf 31339772813353)) (node (lf 712789) (lf 122607895380024) (lf 712789) (lf 712789)) (node (lf 2023647) (lf 7674692302657953431590) (lf 2023647) (lf 2023647))) (node (node (lf 14832377997) (lf 1134986279256260624) (lf 14832377997) (lf 14832377997)) (node (lf 96718788228421268019740704) (lf 9298023804341949300790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123709890896033) (lf 1062970465587028060) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359023) (lf 129749620686896) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8117504250012521594950) (lf 1409359877)) (node (lf 57727649128487) (lf 100059182432280) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 860264503768612872) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 666609713886167052) (lf 7449731119) (lf 7449731119))) (node (node (lf 1207006482449645572) (lf 963877533915988008) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 62125695639569) (lf 864783491727261736) (lf 62125695639569) (lf 62125695639569)) (node (lf 63228026216531) (lf 882796792805621798) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615707) (lf 909808493555744788) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801122323) (lf 113260637044812) (lf 46732801122323) (lf 46732801122323)) (node (lf 33539064487979) (lf 8265096203806836424750) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 1004413780731969604) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050817) (lf 7305739408983605051434) (lf 17249050817) (lf 17249050817))) (node (node (lf 221199) (lf 7895990169053459496976) (lf 221199) (lf 221199)) (node (lf 97926681115943859833552900) (lf 8265069188806141919290) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 6789068426640514777096) (lf 1876163) (lf 1876163)) (node (lf 3211577) (lf 891810589734125618) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 756694357259911184) (lf 2617319431) (lf 2617319431)) (node (lf 101166412513416) (lf 102259682131992) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644899552838074382) (lf 122604674154504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 990868890009862156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745239183) (lf 981880387217866798) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322978) (lf 9298023796645367906344) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 122607492284464) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227553884) (lf 8707691946493453205524) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 981901280086278228) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 1008908577555300404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 1004417079401119814) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211529) (lf 990893079265738800) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 7084387473004291375120) (lf 1564815) (lf 1564815)) (node (lf 5436399685) (lf 8855392024062220468288) (lf 5436399685) (lf 5436399685)) (node (lf 893029) (lf 765686706665242632) (lf 893029) (lf 893029)) (node (lf 3342661) (lf 8117450199120411656248) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1677860873) (lf 1008913528579162128) (lf 1677860873) (lf 1677860873)) (node (lf 8633913991695749628042) (lf 123151745384472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412365) (lf 1004423672578670604) (lf 53331750412365) (lf 53331750412365)) (node (lf 7718199347) (lf 7453331359479384997900) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849072140) (lf 837769597188259894) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 8855446054063609479208) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330671253) (lf 129755190755376) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056863) (lf 936830093333495828) (lf 1056863) (lf 1056863))) (node (node (lf 1532059) (lf 1080987068958376032) (lf 1532059) (lf 1532059)) (node (lf 16980123837) (lf 981901273039798324) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 122609103339594) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 936857579513495600) (lf 3473695) (lf 3473695))) (node (node (lf 1368227) (lf 1134986279256686608) (lf 1368227) (lf 1368227)) (node (lf 860241) (lf 981901273039798348) (lf 860241) (lf 860241)) (node (lf 13282160193960349040680) (lf 7674647250169005228040) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293523) (lf 882808888037507132) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 8117477227315245695044) (lf 1138823)) (node (lf 127005338427527) (lf 92364077334552) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 8855401042256591503444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590604) (lf 882780300735184904) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476787339) (lf 123156241842200) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 1135039055815114776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085573265) (lf 990873288258060308) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023655) (lf 8707800028486463782924) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 927848738507571264) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 7896071250339426730030) (lf 31339772715033) (lf 31339772715033)) (node (lf 712729) (lf 909832140706365500) (lf 712729) (lf 712729)) (node (lf 1827007) (lf 7674728331454972461094) (lf 1827007) (lf 1827007))) (node (node (lf 14832607381) (lf 7084306408210998558736) (lf 14832607381) (lf 14832607381)) (node (lf 1153027620231151776) (lf 1080963973643862070) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005126304) (lf 5460866824533992112136) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178801) (lf 7674674294856513683506) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106501) (lf 3391869) (lf 1062958370959196230) (lf 106501)) (node (lf 3288670217) (lf 116553870114840) (lf 3288670217) (lf 3288670217)) (node (lf 59928820162573) (lf 1004393985495842824) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 7305577262904345001996) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155211) (lf 1080956280485314600) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795094032) (lf 1080956277062271016) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102158438002440724053245970) (lf 1004418176765280294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599019) (lf 7305712375291212873748) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981044251920580612) (lf 117660831105100) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665770) (lf 8855446057362144362542) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 945863680263340100) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248952545) (lf 7674728333653995716650) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 819734300642934800) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 9298239979323086733370) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 7453151213295266594824) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 8707773027779420438578) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 819744752043212816) (lf 11208302727) (lf 11208302727)) (node (lf 32438747488267) (lf 105558217064472) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967751) (lf 1004393985764278284) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991998988336) (lf 7231925394598193938444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745222791) (lf 1080971124630487086) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 1080956277062467624) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995625029) (lf 122608163455024) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599021) (lf 846758100785922068) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429905047) (lf 1135023667417153620) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1008911876090232884) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 108864469794886) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326221) (lf 909830483788398640) (lf 3326221) (lf 3326221))) (node (node (lf 2214797329) (lf 864770298393133072) (lf 2214797329) (lf 2214797329)) (node (lf 663623) (lf 9298122889031309770816) (lf 663623) (lf 663623)) (node (lf 1876165) (lf 801715503818473480) (lf 1876165) (lf 1876165)) (node (lf 3293515) (lf 891813888269008952) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92918464454791) (lf 92369915805720) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349197) (lf 1008919572671741976) (lf 15906349197) (lf 15906349197)) (node (lf 7583965263) (lf 1062972117002059788) (lf 7583965263) (lf 7583965263)) (node (lf 1990835) (lf 8707709956493916209164) (lf 1990835) (lf 1990835))) (node (node (lf 114908697059469) (lf 981891933365026870) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957927) (lf 837765192095268910) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151175) (lf 1004410480989077554) (lf 5839151175) (lf 5839151175)) (node (lf 909407) (lf 765703203097755686) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 756683904919994384) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 1008923970718318644) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1004423677142073424) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 936859778536783920) (lf 3195173) (lf 3195173))) (node (node (lf 160535408967720) (lf 7896161305839299887120) (lf 160535408967720) (lf 160535408967720)) (node (lf 1663051) (lf 981902372551442508) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 8707664918298619166728) (lf 8255266891) (lf 8255266891)) (node (lf 3391835) (lf 7748542341442337062972) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 936852083566051388) (lf 155653)) (node (lf 30239724216359) (lf 8265105194513416765456) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385855918146) (lf 1080983764853276748) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726059) (lf 7231970428395444469768) (lf 15906726059) (lf 15906726059))) (node (node (lf 92368171745412) (lf 107214597963800) (lf 92368171745412) (lf 92368171745412)) (node (lf 15839232140) (lf 1008922871206674456) (lf 15839232140) (lf 15839232140)) (node (lf 6510223437) (lf 860285395295158292) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 8117450174931155845132) (lf 16309182643) (lf 16309182643))) (node (node (lf 114909770817673) (lf 878307492936286266) (lf 114909770817673) (lf 114909770817673)) (node (lf 7010591510958326464662) (lf 1080959575597154350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1004423675128807474) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105567) (lf 91266444820518) (lf 2105567) (lf 2105567))) (node (node (lf 12684845197) (lf 864770297587499024) (lf 12684845197) (lf 12684845197)) (node (lf 1564847) (lf 1080987063388209204) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 1004423677276291154) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 990906273405468720) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3285391) (lf 8707800059272789360708) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1134999473395925016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 9298239993616737894484) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 8707754990291166740488) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 783718705078321192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 7822203205952626606120) (lf 26941189333009) (lf 26941189333009)) (node (lf 131955422773392) (lf 105014500917286) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781975) (lf 747678908983590932) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 981891934036115520) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710483300376) (lf 954858784151928878) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1549291054145634328) (lf 122608163815484) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658067521) (lf 936839988938145830) (lf 8658067521) (lf 8658067521))) (node (node (lf 990895282853200012) (lf 9297915697060171284496) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 680003) (lf 8855301948771138011194) (lf 680003) (lf 680003)) (node (lf 876647) (lf 7453115184498247565320) (lf 876647) (lf 876647)) (node (lf 3309875) (lf 846774593460338738) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 990902975675990090) (lf 10000343173)) (node (lf 57728186064937) (lf 138546787024920) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 1004410478170505224) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040714415) (lf 8707529812508821061644) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 864786796906020910) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 837761894768394280) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410953375891) (lf 882810541734133802) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250203) (lf 7231952420594004721684) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295408787) (lf 954876383787122766) (lf 14295408787) (lf 14295408787)) (node (lf 138001394393267) (lf 954863182198259764) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 107764958167108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 846774590507466800) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 1008885487811067920) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 1008911876090331200) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 6567788562548890320904) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 7231970454783723536440) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 927831143100301328) (lf 13355901063) (lf 13355901063)) (node (lf 12550791339) (lf 1008911876090232856) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297862) (lf 882810539720867852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731837136) (lf 7305739392490930634764) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 26939175837705) (lf 107215269134388) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639445) (lf 8265096200508301541416) (lf 3825639445) (lf 3825639445)) (node (lf 5704818709) (lf 122608834625584) (lf 5704818709) (lf 5704818709)) (node (lf 17249050845) (lf 882786897804951572) (lf 17249050845) (lf 17249050845))) (node (node (lf 84626873552489231146975240) (lf 1080981571400237142) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953559227) (lf 123151745384500) (lf 12953559227) (lf 12953559227)) (node (lf 123709890978005) (lf 1004417079669555274) (lf 123709890978005) (lf 123709890978005)) (node (lf 3178773) (lf 891820483057057840) (lf 3178773) (lf 3178773))) (node (node (lf 6510092321) (lf 9298023783451228373008) (lf 6510092321) (lf 6510092321)) (node (lf 7047012361) (lf 9298239982621621616704) (lf 7047012361) (lf 7047012361)) (node (lf 16040911047) (lf 909801896485978120) (lf 16040911047) (lf 16040911047)) (node (lf 3440975) (lf 8707854095871248138296) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 1062952873401057340) (lf 155659)) (node (lf 10847144912193109426215) (lf 8855446040869469945872) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 99740291233317385788735498) (lf 1135039055815114828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 7748479262460251439112) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 10939367448) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 1008923970718318616) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 1004410478975811604) (lf 53331750395921) (lf 53331750395921)) (node (lf 2072805) (lf 891789699013197836) (lf 2072805) (lf 2072805))) (node (node (lf 936836693155233932) (lf 981886984287633466) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653868811560468630) (lf 8855256906177794457646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 882806688410271800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056415) (lf 8707664934791293583398) (lf 2056415) (lf 2056415))) (node (node (lf 12684894357) (lf 981863889643962384) (lf 12684894357) (lf 12684894357)) (node (lf 96718788228421268288241712) (lf 864791189114060854) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843297) (lf 120959097700444) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 115455700910128) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 8707854102468317904964) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1008901980485435416) (lf 2751782921) (lf 2751782921)) (node (lf 51132458688525) (lf 9298167937122211463254) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 936823496263729160) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 92369916100648) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688721) (lf 9297942731852075089960) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 860288695038050342) (lf 1728595) (lf 1728595)) (node (lf 2105529) (lf 828743699055116308) (lf 2105529) (lf 2105529))) (node (node (lf 7748434236364146507923) (lf 1080971125838446656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 7822347324439237607470) (lf 12953526441) (lf 12953526441)) (node (lf 51133398212635) (lf 1004411581708681284) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105597) (lf 936842186350526506) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 7084333429808762830864) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 1008908577555447866) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 8707493781512778776584) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 882803390479368242) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 8707854109065387671632) (lf 13221666949)) (node (lf 101166412513416) (lf 1080963973643681816) (lf 101166412513416) (lf 101166412513416)) (node (lf 100948774286038799349235726) (lf 1004423672310235144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 882782497342357516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 954858789453594670) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 7896071247040891846696) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929188018558074372242) (lf 990896932791222314) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 7748461254658811691028) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1080977171206242382) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 864793387331960884) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1062957271447494724) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326211) (lf 882806686598234160) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 819734302119346192) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 9298086860234290741312) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258181) (lf 7305658325498614562824) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 7453367412465659838520) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1140924423) (lf 963877532305375248) (lf 1140924423) (lf 1140924423)) (node (lf 15772115115) (lf 116553870311448) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 1004413776973873164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541456) (lf 8707691942095406694412) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 82208726765350394861289480) (lf 123158389325876) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424767508531) (lf 8265123222106065813544) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916741) (lf 122609640030256) (lf 14295916741) (lf 14295916741)) (node (lf 16980353213) (lf 7748542319452104507412) (lf 16980353213) (lf 16980353213))) (node (node (lf 6107389979) (lf 1008926176385433690) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 1008919572671742004) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 1004423676739420234) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 990899676335603760) (lf 3490073) (lf 3490073))) (node (node (lf 12953329809) (lf 981863889644388368) (lf 12953329809) (lf 12953329809)) (node (lf 860229) (lf 1008919572671742028) (lf 860229) (lf 860229)) (node (lf 15503777959) (lf 1062924286098276360) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 7674728343549600366652) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 8707755023276515573828) (lf 1204357)) (node (lf 127005338443943) (lf 92362466721816) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 8855446074954330406990) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930637) (lf 7305793433487435923464) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 117658683621400) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 1135026961187029016) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 1004413777510744084) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 8707773006888699510796) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 105564055633984) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 8855274920576303972398) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167513) (lf 882810542942093372) (lf 5839167513) (lf 5839167513)) (node (lf 2023615) (lf 846767996390572070) (lf 2023615) (lf 2023615))) (node (node (lf 14832607393) (lf 6420223621556246741008) (lf 14832607393) (lf 14832607393)) (node (lf 869299194305118368) (lf 954863182198439990) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153045214564942032) (lf 1062972122370768988) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408175) (lf 6936804531906789441586) (lf 3408175) (lf 3408175)))) (node (node (node (lf 73733) (lf 3187075) (lf 936857581124190278) (lf 73733)) (node (lf 57728185999399) (lf 102258474123288) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 630578720997998600) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 6567707499954620760076) (lf 16175194347) (lf 16175194347))) (node (node (lf 1207006482650996740) (lf 981877088682983464) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 62126769446929) (lf 92364077432872) (lf 62126769446929) (lf 62126769446929)) (node (lf 50033618214931) (lf 1004410480183771174) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615675) (lf 936830091722620948) (lf 8389615675) (lf 8389615675))) (node (node (lf 29138736029701) (lf 116559171977292) (lf 29138736029701) (lf 29138736029701)) (node (lf 67624059232307) (lf 8855392014166615818286) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003542139091) (lf 936856487451033668) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 7674692304856976687146) (lf 2105585) (lf 2105585))) (node (node (lf 188431) (lf 8264925050528321617936) (lf 188431) (lf 188431)) (node (lf 125358554259650) (lf 8265096210403906191418) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876131) (lf 6936642379230459625480) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 8707755013380910923826) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 4765048839) (lf 4765048839)) (node (lf 101166412513416) (lf 981886979388424216) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300615) (lf 1062924286098661384) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991999184976) (lf 76972793659404) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892722831) (lf 1008901984982138926) (lf 13892722831) (lf 13892722831)) (node (lf 1089971177395601554) (lf 954855485617045544) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 122607894986800) (lf 6241820755) (lf 6241820755)) (node (lf 14020102025499227553852) (lf 7231970434992514236436) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429642899) (lf 1008922875703066708) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 1080966172666970164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 945864779774967878) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293449) (lf 101162049536048) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 837748700628860944) (lf 1826959) (lf 1826959)) (node (lf 581701) (lf 9298113881832055013440) (lf 581701) (lf 581701)) (node (lf 827461) (lf 7231889363602151653384) (lf 827461) (lf 827461)) (node (lf 3162443) (lf 882806689014251576) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2751602697) (lf 1080953530431176720) (lf 2751602697) (lf 2751602697)) (node (lf 12684976269) (lf 131948912148504) (lf 12684976269) (lf 12684976269)) (node (lf 62127843434573) (lf 105012756545548) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023667) (lf 7748479264659274694668) (lf 2023667) (lf 2023667))) (node (node (lf 82209907429036952849072136) (lf 864791194952532022) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93694038668630720082395158) (lf 9298167911833444024360) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832803989) (lf 129757338239024) (lf 14832803989) (lf 14832803989)) (node (lf 1007735) (lf 8707800032884510294036) (lf 1007735) (lf 1007735))) (node (node (lf 1794203) (lf 1135030262339436640) (lf 1794203) (lf 1794203)) (node (lf 2072765) (lf 1008922871206674484) (lf 2072765) (lf 2072765)) (node (lf 16980386013) (lf 1062960575552520266) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 990900775847247920) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 7822347307946563190800) (lf 1400995) (lf 1400995)) (node (lf 663561) (lf 1008922871206674508) (lf 663561) (lf 663561)) (node (lf 1925227) (lf 7748434226463977652232) (lf 1925227) (lf 1925227)) (node (lf 3211609) (lf 8707746011679214305340) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 909834883848290372) (lf 1204359)) (node (lf 127005875298439) (lf 954855485616750616) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388921925) (lf 8265123246295321624660) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091627) (lf 8707745983091911983112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 123158389325848) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 783718697629237288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178595473) (lf 105013293416468) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023639) (lf 8707809035685718540300) (lf 2023639) (lf 2023639))) (node (node (lf 10403094675) (lf 954870336271843392) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 8265006131814288850990) (lf 35737953542185) (lf 35737953542185)) (node (lf 794709) (lf 1004413780195098684) (lf 794709) (lf 794709)) (node (lf 9445859000902036996286) (lf 882796793409601574) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832607373) (lf 756683907336044560) (lf 14832607373) (lf 14832607373)) (node (lf 1153027620231119008) (lf 1135007169977614390) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564843680) (lf 630578717843881992) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211569) (lf 7748461271151486107698) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 8117504252211544850506) (lf 4630618117)) (node (lf 7046832169) (lf 117653515960344) (lf 7046832169) (lf 7046832169)) (node (lf 59929625468997) (lf 105012487651336) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 7453151215494289850380) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 1134999476013858856) (lf 9731940485) (lf 9731940485)) (node (lf 1466419) (lf 1134999473396023336) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 1004423674323501094) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599003) (lf 7674647256766074994708) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981059645284720658) (lf 123156241842252) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 94905178124558541550665754) (lf 9298167915131978907694) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 1004418178778546244) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952513) (lf 882798992432857130) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 837748699420852240) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 927847081589702720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 7748299118475156291592) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 8117504239017405317170) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 837759150552727568) (lf 13355786375) (lf 13355786375)) (node (lf 58827831894059) (lf 927847081589604376) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912858267791) (lf 860280996711710732) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 7305712370893166362636) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706439) (lf 1135002774548742190) (lf 13892706439) (lf 13892706439)) (node (lf 3825639475) (lf 1134999473396219944) (lf 3825639475) (lf 3825639475)) (node (lf 51132995624981) (lf 107764957872176) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599005) (lf 7305793440084505690132) (lf 16980599005) (lf 16980599005))) (node (node (lf 963870385950048390) (lf 981902379597906006) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026805) (lf 1080969471201902644) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057741) (lf 108858631249990) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375377) (lf 936852081955274800) (lf 3375377) (lf 3375377))) (node (node (lf 4362346521) (lf 7822284257551779889168) (lf 4362346521) (lf 4362346521)) (node (lf 7047094343) (lf 8265123235300205346880) (lf 7047094343) (lf 7047094343)) (node (lf 1892455) (lf 828737101985349640) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7674755362948341383224) (lf 3342667) (lf 3342667)))) (node (node (node (lf 92918464454789) (lf 107213658325016) (lf 92918464454789) (lf 92918464454789)) (node (lf 12617859212) (lf 1080977167783411736) (lf 12617859212) (lf 12617859212)) (node (lf 5436465169) (lf 1004393986301149204) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 7305793435686459179020) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059465) (lf 1008906383028650038) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 864786790262145070) (lf 101717107957911) (lf 101717107957911)) (node (lf 7986667591) (lf 891817741525762098) (lf 7986667591) (lf 7986667591)) (node (lf 115457138689183988937637950) (lf 801731996492890150) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 783705503086870544) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 1080981565829988404) (lf 516143) (lf 516143)) (node (lf 794719) (lf 114362027933776) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 990902974870536240) (lf 3227941) (lf 3227941))) (node (node (lf 160535408869380) (lf 8265096187314162008080) (lf 160535408869380) (lf 160535408869380)) (node (lf 50033081294923) (lf 1008923970718318668) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 6936804508817045258248) (lf 7181262891) (lf 7181262891)) (node (lf 3473755) (lf 8117477222917199183932) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3293533) (lf 8707800054874742849596) (lf 548869)) (node (lf 30239724199943) (lf 8855401004873196158992) (lf 30239724199943) (lf 30239724199943)) (node (lf 99739700883462732043010058) (lf 1135026961187029068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 7305757404690416893960) (lf 16040943819) (lf 16040943819))) (node (node (lf 92368641532038) (lf 107214866432024) (lf 92368641532038) (lf 92368641532038)) (node (lf 1433647) (lf 1080980466318344216) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 860290892853379092) (lf 7583965261) (lf 7583965261)) (node (lf 2072819) (lf 882782499758440460) (lf 2072819) (lf 2072819))) (node (node (lf 720655664502898824) (lf 102265520750650) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 1135002771930906670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 105015306682418) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105535) (lf 6936777503711955402790) (lf 2105535) (lf 2105535))) (node (node (lf 14832328845) (lf 79169937670160) (lf 14832328845) (lf 14832328845)) (node (lf 1581121) (lf 1135030259721961524) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 115455701016658) (lf 1827035) (lf 1827035)) (node (lf 3211559) (lf 114356189265968) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3408241) (lf 945863680867319876) (lf 1597579)) (node (lf 1384489) (lf 864786790262095896) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 8265123247394833252438) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980517101) (lf 909801898499457032) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 819747502097350696) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 7895990182247599030312) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898670224) (lf 122606686961702) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 7305676346494193844244) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719529) (lf 1008901980485681198) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794139) (lf 1062954528037240892) (lf 1794139) (lf 1794139)) (node (lf 8657969249) (lf 945847188192903206) (lf 8657969249) (lf 8657969249))) (node (node (lf 990895282450497676) (lf 783705503489703952) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1614019) (lf 9298023806540972556346) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 7674476113383164837896) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 7305793456577180106802) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 8707854105766852788298) (lf 13221568645)) (node (lf 57727649128457) (lf 864791188308672536) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 891817738707189768) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 6567788564747913576460) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 878307492130979886) (lf 1140973575) (lf 1140973575)) (node (lf 11289920813158069854226) (lf 8855274917277769089064) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 133605092909203) (lf 1004410480452206634) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 7305739396888977145876) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408773) (lf 963883583041880142) (lf 14295408773) (lf 14295408773)) (node (lf 138001394393259) (lf 1008906378532012084) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 107759119622212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 882803388063301680) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 1080943082922737680) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 1080969471202000960) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 7674692312553558081592) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 954852740864573456) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 1080969471201902616) (lf 11745452171) (lf 11745452171)) (node (lf 8191291231262545068174) (lf 882782499154460684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541484) (lf 7453313345080875483148) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361882121) (lf 116561319460916) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074901) (lf 8855392010868080934952) (lf 4094074901) (lf 4094074901)) (node (lf 51132995510293) (lf 111063492804656) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249050813) (lf 8707745989688981749780) (lf 17249050813) (lf 17249050813))) (node (node (lf 1269787) (lf 1135024764781297750) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 131948912148532) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218715) (lf 1004418179181199434) (lf 139103322218715) (lf 139103322218715)) (node (lf 3277077) (lf 909834881834975280) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 927820693310636048) (lf 1319057) (lf 1319057)) (node (lf 663621) (lf 954876376337989708) (lf 663621) (lf 663621)) (node (lf 16040911015) (lf 936823494652854280) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 1062950674377801784) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 9518817189505810874372) (lf 3440993) (lf 7453376426261984362564) (lf 9518817189505810874372)) (node (lf 10847144907794660253702) (lf 9298167898639304491024) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129207314800843) (lf 7896161339924160348238) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 8117414143935113560072) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 5100822552) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 1080981565829988376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 891817739512496148) (lf 62127843418129) (lf 62127843418129)) (node (lf 2072789) (lf 7674755338759085572108) (lf 2072789) (lf 2072789))) (node (node (lf 936836693155233928) (lf 1008908582051905594) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1515577) (lf 7084387489496965791790) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1004411580903374904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056383) (lf 828753597881057318) (lf 2056383) (lf 2056383))) (node (node (lf 14832378005) (lf 1008885487810838544) (lf 14832378005) (lf 14832378005)) (node (lf 96718788228421268288241696) (lf 8265006136212335362102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095471648) (lf 120953259155548) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309867) (lf 120953259130928) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3539313) (lf 1062957271447568452) (lf 1089541)) (node (lf 7046766631) (lf 1080959575597105176) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710733) (lf 8855446081551400173658) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 990866691792273416) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797105876965343236) (lf 954855490918711336) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 819747494782468136) (lf 35737416572945) (lf 35737416572945)) (node (lf 50033618231379) (lf 1004403883113906214) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181884600) (lf 882786895388868628) (lf 17181884600) (lf 17181884600))) (node (node (lf 1220629) (lf 1135012670153392192) (lf 1220629) (lf 1220629)) (node (lf 105565532897448) (lf 7896161322331974303790) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357961242) (lf 909834889686761540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050865) (lf 6936777505910978658346) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 783705505100316688) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1080966172667117626) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 666607514862911496) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 8707746006181656166450) (lf 3506487) (lf 3506487)))) (node (node (node (lf 882786900221427845) (lf 3539327) (lf 1062963868517335120) (lf 882786900221427845)) (node (lf 12349415590) (lf 1135007169977434136) (lf 12349415590) (lf 12349415590)) (node (lf 100949364644900102929465358) (lf 105012488110088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 891789696731316236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956875) (lf 954870335063883822) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 8265006128515753967656) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 105014769811498) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727732019293) (lf 8117396136133673811988) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838675991) (lf 1135020366734786638) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 102259682132020) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817037) (lf 1062972120760156228) (lf 53332555817037) (lf 53332555817037)) (node (lf 3482023) (lf 909828284765110320) (lf 3482023) (lf 3482023))) (node (node (lf 1564823) (lf 7822239221555506102288) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 7896161332227578953792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 860261) (lf 7674593206973476683784) (lf 860261) (lf 860261)) (node (lf 3260741) (lf 7674728341350577111096) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1140924421) (lf 981874338628845584) (lf 1140924421) (lf 1140924421)) (node (lf 15771984011) (lf 117653516156952) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 1004417075508805644) (lf 1712209) (lf 1712209)) (node (lf 140753663525072) (lf 7231970430594467725324) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 82209907356971112272592904) (lf 131952334995508) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 8855419032465845207080) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916693) (lf 122610311200816) (lf 14295916693) (lf 14295916693)) (node (lf 9445872513899808129212) (lf 909808495569223700) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269907) (lf 1080983768276009050) (lf 1269907) (lf 1269907)) (node (lf 1581245) (lf 1080977167783411764) (lf 1581245) (lf 1581245)) (node (lf 16980353243) (lf 111063493050442) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 107759119401008) (lf 3522841) (lf 3522841))) (node (node (lf 15100813457) (lf 1008885487811264528) (lf 15100813457) (lf 15100813457)) (node (lf 565257) (lf 1080977167783411788) (lf 565257) (lf 565257)) (node (lf 1108016365720617126) (lf 7231925392399170682888) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195219) (lf 7748515319844572790844) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 7674755369545411149892) (lf 1335429)) (node (lf 127005875314855) (lf 819747494782369816) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053955576127045770) (lf 9298167932724164952142) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314408036) (lf 7453367386077380771848) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 117660831105048) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 1080987063388209176) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1004418175557320724) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 8117504218126684389388) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 107215269232704) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 864786791067549742) (lf 35737953558569) (lf 35737953558569)) (node (lf 794711) (lf 882808887433527356) (lf 794711) (lf 794711)) (node (lf 1958111) (lf 7305793449980110340134) (lf 1958111) (lf 1958111))) (node (node (lf 12684796045) (lf 756683905725431824) (lf 12684796045) (lf 12684796045)) (node (lf 1153027620231151800) (lf 981884780365316150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1013431976714698912) (lf 129749620686943) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457327) (lf 7231952437086679138354) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 990900776652734534) (lf 4630585349)) (node (lf 57727112241161) (lf 105557411659800) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625501773) (lf 860268901815189512) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194343) (lf 6789068428839538032652) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 1008898686447255592) (lf 9731940491) (lf 9731940491)) (node (lf 11215908654132681310224) (lf 963862685005807656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 63228026183699) (lf 1004411579695415334) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255135803) (lf 81370840170516) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801155093) (lf 116561319460940) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 9298113871936450363438) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 936856481008582724) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105569) (lf 7305793452179133595690) (lf 2105569) (lf 2105569))) (node (node (lf 778255) (lf 8855220860888101011472) (lf 778255) (lf 778255)) (node (lf 116561454579844) (lf 8265105217603160948794) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925351) (lf 7231790284410349322248) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 8117477217419641045042) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 9597689991) (lf 9597689991)) (node (lf 12349415560) (lf 1008908577555300376) (lf 12349415560) (lf 12349415560)) (node (lf 131405666967755) (lf 860268902083624972) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184944) (lf 1062926485121531916) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376418857106) (lf 981877083783921704) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 105015977410608) (lf 5704933445) (lf 5704933445)) (node (lf 14020102025499227422780) (lf 7305757411287486660628) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159239) (lf 1008922877850550356) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 105558217064500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 1004418178912763974) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178765) (lf 1062950674377408560) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627507527822) (lf 8855274904083629555728) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047012421) (lf 8265105220901695832128) (lf 7047012421) (lf 7047012421)) (node (lf 1941733) (lf 7305676339897124077576) (lf 1941733) (lf 1941733)) (node (lf 3244363) (lf 8707746009480191049784) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2751668233) (lf 1080971122617221136) (lf 2751668233) (lf 2751668233)) (node (lf 15906349227) (lf 138546787221528) (lf 15906349227) (lf 15906349227)) (node (lf 44535523155985) (lf 76972794044428) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056435) (lf 8117414146134136815628) (lf 2056435) (lf 2056435))) (node (node (lf 82209907429036952849055752) (lf 927841589735833654) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855638) (lf 9298239969427482083368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295802005) (lf 860290894866645042) (lf 14295802005) (lf 14295802005)) (node (lf 1007727) (lf 1062930883168501780) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 1135030264486920288) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 1080980466318344244) (lf 532543) (lf 532543)) (node (lf 16980353237) (lf 1062960569982378058) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 108858631045168) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 8043708236831480463376) (lf 1466531) (lf 1466531)) (node (lf 7047094281) (lf 1080980466318344268) (lf 7047094281) (lf 7047094281)) (node (lf 7315742795) (lf 8117369107938839773192) (lf 7315742795) (lf 7315742795)) (node (lf 3277145) (lf 7453376421863937851452) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 8707773037675025088580) (lf 1335431)) (node (lf 6715398561535624495238) (lf 963862685005709336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132727140427) (lf 8855419056655101018196) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175177963) (lf 7674737322161552801800) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476885643) (lf 131952334995480) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 7084333443002902364200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353681) (lf 122605479460884) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023607) (lf 990868890815528972) (lf 2023607) (lf 2023607))) (node (node (lf 12013707411) (lf 963875884313002048) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 8855301942174068244526) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510256153) (lf 945860937725395004) (lf 6510256153) (lf 6510256153)) (node (lf 2105473) (lf 891803992664358950) (lf 2105473) (lf 2105473))) (node (node (lf 846764701211852940) (lf 7822176171160722800656) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 565315) (lf 9298167919530025418806) (lf 565315) (lf 565315)) (node (lf 843877) (lf 6567671468958578475016) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 828760194950823986) (lf 3244337) (lf 3244337)))) (node (node (node (lf 172037) (lf 3441021) (lf 936859780147445834) (lf 172037)) (node (lf 3825541129) (lf 119852807651352) (lf 3825541129) (lf 3825541129)) (node (lf 51132458639373) (lf 860285394489851912) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 7674512144379207122956) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 95668450787374) (lf 9731940485) (lf 9731940485)) (node (lf 32439284441139) (lf 7084369471799921393704) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 105014501376038) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980598971) (lf 7748434233061047418900) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840614172431630340) (lf 123158389325900) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 9298239972726016966702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 990899682979577924) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248821441) (lf 891806191687614506) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 864770297587728400) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 954868679756578880) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 666607518621007880) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 936846586007912498) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577880973322) (lf 954868679756480536) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 131405532717255) (lf 105012756086796) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279994892218925104) (lf 801717706465624076) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892968591) (lf 100066497314868) (lf 13892968591) (lf 13892968591)) (node (lf 4094074931) (lf 7822347321140702724136) (lf 4094074931) (lf 4094074931)) (node (lf 46734814781461) (lf 107758515421232) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598973) (lf 7453367392674450538516) (lf 16980598973) (lf 16980598973))) (node (node (lf 31337759285257) (lf 1008923975214694486) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 116553870311476) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556749) (lf 122608834904134) (lf 68725718556749) (lf 68725718556749)) (node (lf 3457297) (lf 990895278289027120) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 7896071233846752313360) (lf 6509830169) (lf 6509830169)) (node (lf 5436399625) (lf 9298140903429819285568) (lf 5436399625) (lf 5436399625)) (node (lf 7047274567) (lf 846751500763267080) (lf 7047274567) (lf 7047274567)) (node (lf 3391821) (lf 8707773031077955321912) (lf 3391821) (lf 3391821)))) (node (node (node (lf 756683911430455428) (lf 95668450738200) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15839232170) (lf 1135020364117164056) (lf 15839232170) (lf 15839232170)) (node (lf 62128917192783) (lf 860280997248581652) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 7453367388276404027404) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 1008913531129298998) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 95662612316206) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1004411580500721714) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105595) (lf 828753594659766310) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 79168327057424) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 1008926169741606964) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 114356189388880) (lf 778331) (lf 778331)) (node (lf 3260709) (lf 111057654333488) (lf 3260709) (lf 3260709))) (node (node (lf 1315106070263562244) (lf 8855391997673941401616) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 58829174317131) (lf 1080981565829988428) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040960235) (lf 7231952413996934955016) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 909830485801779260) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 990895279094595644) (lf 90119)) (node (lf 56628540203047) (lf 8265123208911926280208) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 1080987063388209228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 7453331357280361742344) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368641532036) (lf 105564055535640) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941189349415) (lf 1135023662652096536) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448785) (lf 882810540257738772) (lf 5436448785) (lf 5436448785)) (node (lf 1990869) (lf 8707745985290935238668) (lf 1990869) (lf 1990869))) (node (node (lf 7674566190327676371080) (lf 927843788759089210) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 122607492726834) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056439) (lf 7231925408891845099558) (lf 2056439) (lf 2056439))) (node (node (lf 14832607387) (lf 954842291477086224) (lf 14832607387) (lf 14832607387)) (node (lf 35738222010417) (lf 1135039055815114804) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827031) (lf 122609640210514) (lf 1827031) (lf 1827031)) (node (lf 3424553) (lf 1062963868517138480) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335443) (lf 3457393) (lf 8707809066472044118084) (lf 1335443)) (node (lf 3288670247) (lf 95662612267032) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 8855419057754612645974) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 8707773004689676255240) (lf 16980484325) (lf 16980484325))) (node (node (lf 42332338626565) (lf 837761900606865448) (lf 42332338626565) (lf 42332338626565)) (node (lf 35737416622097) (lf 8264925063722461151272) (lf 35737416622097) (lf 35737416622097)) (node (lf 1080987069898670224) (lf 860285396503117862) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577650871) (lf 7748398204264028389396) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1008913531800387648) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 1080959575597350958) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 891820491177246788) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969217) (lf 990883184466690086) (lf 8657969217) (lf 8657969217))) (node (node (lf 990895282853150860) (lf 6715398548333900709904) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1630403) (lf 954865381221695546) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 8117197971152999383048) (lf 942187) (lf 942187)) (node (lf 3359031) (lf 7453367409167124955186) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 1062960569982451786) (lf 10000375941)) (node (lf 89464347826477860678582280) (lf 100060658843672) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523139655) (lf 1004411577682149384) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 747674510937079820) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 95668450983982) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357227327506) (lf 864783492532666408) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 8929206034056162730178) (lf 1004411579963850794) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846119099) (lf 7453313349478921994260) (lf 16846119099) (lf 16846119099))) (node (node (lf 116558232961156) (lf 981897979403911246) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 1080963973643681844) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 122608700686404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 936846584397054000) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 1134986279256490000) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 1135012667535753280) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8929278100447367282850) (lf 6936723444023752441864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 846777891995222072) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 954870333050617872) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 1135012667535654936) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125297806) (lf 1004410478438940684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124990160) (lf 8117396131735627300876) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 44533509398541) (lf 117660831105076) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363464596172608782356) (lf 9298113868637915480104) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510330785989) (lf 122609103093808) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980484317) (lf 7453376399873705295892) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959644179) (lf 1135024766928781398) (lf 3959644179) (lf 3959644179)) (node (lf 1548475) (lf 138546787221556) (lf 1548475) (lf 1548475)) (node (lf 15101305051) (lf 990902981514461258) (lf 15101305051) (lf 15101305051)) (node (lf 3293461) (lf 936856480001851440) (lf 3293461) (lf 3293461))) (node (node (lf 1581217) (lf 954842291477512208) (lf 1581217) (lf 1581217)) (node (lf 7047094341) (lf 963883575726948428) (lf 7047094341) (lf 7047094341)) (node (lf 16577781959) (lf 990866690986606600) (lf 16577781959) (lf 16577781959)) (node (lf 3490127) (lf 7305793462074738245692) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 7674737355146901635140) (lf 1106053)) (node (lf 100617059377319) (lf 9298239956233342550032) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 8265105228598277226574) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 846751503716155400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 13086851096) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 1135024762163740696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 1004411578487455764) (lf 7584096337) (lf 7584096337)) (node (lf 1876181) (lf 8117477196528920117260) (lf 1876181) (lf 1876181))) (node (node (lf 936836693155217544) (lf 1080966176089964602) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558581) (lf 7822257252446690033710) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272597) (lf 1004413779926663224) (lf 6510272597) (lf 6510272597)) (node (lf 2023663) (lf 7305757421183091310630) (lf 2023663) (lf 2023663))) (node (node (lf 12684894349) (lf 1080943082922508304) (lf 12684894349) (lf 12684894349)) (node (lf 96718788228421268288176160) (lf 8855301946572114755638) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141302345474257) (lf 122610311299164) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326251) (lf 1062970465587003440) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3252619) (lf 8707773038774536716358) (lf 872488965)) (node (lf 26940786663433) (lf 1135002771930857496) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140421) (lf 9298167939321234718810) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 1062924286098735112) (lf 7584210991) (lf 7584210991))) (node (node (lf 1207006482650996746) (lf 963862690173468712) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 62126769446953) (lf 837761893560385576) (lf 62126769446953) (lf 62126769446953)) (node (lf 63228026200147) (lf 882810541465698342) (lf 63228026200147) (lf 63228026200147)) (node (lf 2056315) (lf 891794094777827348) (lf 2056315) (lf 2056315))) (node (node (lf 29138736029715) (lf 1135014321366990912) (lf 29138736029715) (lf 29138736029715)) (node (lf 1531963) (lf 8043735274921919152174) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 909834883244310596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050849) (lf 7231925411090868355114) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 7822203192758487072784) (lf 221207) (lf 221207)) (node (lf 5704884293) (lf 1135009369000869946) (lf 5704884293) (lf 5704884293)) (node (lf 1990885) (lf 6567707497755597504520) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 8117459203021131530290) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 89619861536784) (lf 1062970465587101788) (lf 1105927)) (node (lf 11342758024) (lf 864793387331960856) (lf 11342758024) (lf 11342758024)) (node (lf 100949364644900102929432590) (lf 74773770788872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 909804095509233676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956871) (lf 963877534318641198) (lf 9731956871) (lf 9731956871)) (node (lf 837769598262853778) (lf 8855301938875533361192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 1062954526829281322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 828743702276407316) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 963886881576763476) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 954865381221548084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 1004413780866187334) (lf 68725987057755) (lf 68725987057755)) (node (lf 3383707) (lf 945857082320945200) (lf 3383707) (lf 3383707))) (node (node (lf 1826967) (lf 8855256889685120040976) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 8265096213702441074752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 747672311913824264) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 7748515317645549535288) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 1008895936393117712) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649227) (lf 119852807847960) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465229) (lf 945832893937762316) (lf 5436465229) (lf 5436465229)) (node (lf 1990771) (lf 7305757406889440149516) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429028706310520840) (lf 138549404860468) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 65424633258023) (lf 9298140890235679752232) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804037) (lf 12818645040) (lf 14832804037) (lf 14832804037)) (node (lf 1056879) (lf 8707773011286746021908) (lf 1056879) (lf 1056879))) (node (node (lf 1269899) (lf 1080987066810892384) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 963886874261880884) (lf 16980123837) (lf 16980123837)) (node (lf 139103322218709) (lf 111057654505546) (lf 139103322218709) (lf 139103322218709)) (node (lf 3359007) (lf 1062957271447273520) (lf 3359007) (lf 3359007))) (node (node (lf 15101075617) (lf 1080943082922934288) (lf 15101075617) (lf 15101075617)) (node (lf 7046995977) (lf 963886874261880908) (lf 7046995977) (lf 7046995977)) (node (lf 7584161833) (lf 7305712368694143107080) (lf 7584161833) (lf 7584161833)) (node (lf 3277139) (lf 8117450201319434911804) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 7748542345840383574084) (lf 1597573)) (node (lf 127005875364007) (lf 864783491727163416) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 8265105231896812109908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429734148749317144652) (lf 7674728314962298044424) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624254603) (lf 119859854393368) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 1135030259721961496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132506252353743) (lf 990896931314827284) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023667) (lf 936825695286984716) (lf 2023667) (lf 2023667))) (node (node (lf 5570453523) (lf 927847087293972544) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 7822284274044454305838) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 1004411581171810364) (lf 6510272537) (lf 6510272537)) (node (lf 1958079) (lf 7453367402570055188518) (lf 1958079) (lf 1958079))) (node (node (lf 14832279693) (lf 6862945479326081286160) (lf 14832279693) (lf 14832279693)) (node (lf 9445602264933595545760) (lf 1008906378532192310) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564941984) (lf 129757338239080) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506479) (lf 7305739413381651562546) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 8707854103567829532742) (lf 1409392645)) (node (lf 3825606697) (lf 5100699672) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 1004384089891045384) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194319) (lf 7231790286609372577804) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 1008913530189774888) (lf 9731940491) (lf 9731940491)) (node (lf 11216124835161333678120) (lf 1008898681950601256) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 102157552558725185994768402) (lf 1004413778718703654) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599027) (lf 7231925398996240449556) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836929063844724740) (lf 117658683621452) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 67623924949035) (lf 8855401021365870575662) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139083) (lf 1004417079266902084) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105537) (lf 7453367404769078444074) (lf 2105537) (lf 2105537))) (node (node (lf 86441664369572614215221262) (lf 9297942718657935556624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 9298167921729048674362) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990887) (lf 7305577260705321746440) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 909824988243640370) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 89619861766160) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 1135009369000722456) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 666609717040283660) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225344864161882050265136) (lf 6789203536828359393292) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13892706443) (lf 1080959579020197934) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 1008898681950797864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933397) (lf 103360468844592) (lf 5704933397) (lf 5704933397)) (node (lf 114852675792889672121417788) (lf 7674692292762348781588) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 1080980471888609364) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 954868679756480564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767885) (lf 1004423676470984774) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293453) (lf 882808885621522480) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 9297996761853464100880) (lf 1318945) (lf 1318945)) (node (lf 4765294601) (lf 8855401031261475225664) (lf 4765294601) (lf 4765294601)) (node (lf 15906676933) (lf 765686710423339016) (lf 15906676933) (lf 15906676933)) (node (lf 3260747) (lf 7453376419664914595896) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79790579942186610048679940) (lf 1134996725959720976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906201741) (lf 963883575726948376) (lf 15906201741) (lf 15906201741)) (node (lf 6510223439) (lf 122604942589964) (lf 6510223439) (lf 6510223439)) (node (lf 1990867) (lf 846753702739410956) (lf 1990867) (lf 1990867))) (node (node (lf 79724190736521) (lf 954870335600754742) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 819750793317351470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990909030104334484) (lf 882810542271004722) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007711) (lf 765703199339659302) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 1135039058432458864) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1135023662652096564) (lf 516155) (lf 516155)) (node (lf 1135030266232520916) (lf 1062972121162809418) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178789) (lf 1062958370958917680) (lf 3178789) (lf 3178789))) (node (node (lf 160532187643908) (lf 8265069165716397735952) (lf 160532187643908) (lf 160532187643908)) (node (lf 860169) (lf 1135023662652096588) (lf 860169) (lf 860169)) (node (lf 7315742763) (lf 801715507442368520) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 891816087292264508) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 8117504248913009967172) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1008898681950502936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162635) (lf 8855446078252865290324) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980484331) (lf 8117459179931387346952) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 138549404860440) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 783718699239850024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429430990) (lf 1062954525352886292) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880279) (lf 8707854071681992327180) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 963877535526600768) (lf 14161191059) (lf 14161191059)) (node (lf 31339638497305) (lf 9298023799943902789678) (lf 31339638497305) (lf 31339638497305)) (node (lf 696345) (lf 1004418178241675324) (lf 696345) (lf 696345)) (node (lf 8658067569) (lf 909818391173873702) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889287708812) (lf 8264898028930557345808) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 581699) (lf 864793388137316410) (lf 581699) (lf 581699)) (node (lf 876645) (lf 6936606350433440595976) (lf 876645) (lf 876645)) (node (lf 3162419) (lf 8707691962986127622194) (lf 3162419) (lf 3162419)))) (node (node (node (lf 565253) (lf 3473789) (lf 8707800062571324244042) (lf 565253)) (node (lf 7046897705) (lf 123151745187864) (lf 7046897705) (lf 7046897705)) (node (lf 59928551661581) (lf 882810539452432392) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 7748299120674179547148) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 819750800632234030) (lf 1187981) (lf 1187981)) (node (lf 63225878454323) (lf 819747496258879528) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211795902611) (lf 860285396771553322) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315739) (lf 801722104512135188) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645083369476) (lf 131952334995532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399648939) (lf 864791188308672564) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 990899676537126980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 909820590197129258) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 79169937899536) (lf 1564833) (lf 1564833)) (node (lf 5839118407) (lf 963875879145537600) (lf 5839118407) (lf 5839118407)) (node (lf 1925315) (lf 8707529810309797806088) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 8707800049377184710706) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 878307490117713936) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966160039946) (lf 963875879145439256) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 113813078204559) (lf 860285394758287372) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107217) (lf 8707664920497642422284) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7600842263877932630150) (lf 102265520603188) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3557187605) (lf 7896161319033439420456) (lf 3557187605) (lf 3557187605)) (node (lf 6241820741) (lf 122608700391472) (lf 6241820741) (lf 6241820741)) (node (lf 139105067180221) (lf 7674728321559367811092) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1677893641) (lf 1008923977362178134) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860085) (lf 117653516156980) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669900) (lf 1062958370959122502) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3490065) (lf 103361072824368) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 8265006115321614434320) (lf 4362346513) (lf 4362346513)) (node (lf 860231) (lf 8855446067257749012544) (lf 860231) (lf 860231)) (node (lf 7047274535) (lf 882780298319101960) (lf 7047274535) (lf 7047274535)) (node (lf 3359055) (lf 936849884542795832) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79174032212100) (lf 10939170840) (lf 79174032212100) (lf 79174032212100)) (node (lf 15839084684) (lf 963886874261880856) (lf 15839084684) (lf 15839084684)) (node (lf 53331750412305) (lf 105013292957716) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 7674728317161321299980) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 1080963977066709046) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 954858784151732270) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1004413779524010034) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105591) (lf 846767993437683750) (lf 2105591) (lf 2105591))) (node (node (lf 10403094669) (lf 819734300642705424) (lf 10403094669) (lf 10403094669)) (node (lf 1564859) (lf 1080983764853276724) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 122609505992784) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 1062960569982206000) (lf 3309861) (lf 3309861))) (node (node (lf 160535408967684) (lf 9298113855443775946768) (lf 160535408967684) (lf 160535408967684)) (node (lf 58829979623499) (lf 1135024762163740748) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846266603) (lf 7305739390291907379208) (lf 16846266603) (lf 16846266603)) (node (lf 3539291) (lf 8707773033276978577468) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p28078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc841506d8ada41b214cc38305310a7e1c1829e88d71624235453f8b0a14fa1dac3a507690eee1d283ba87670e941d9441987521062209c3a9082510461d48410a0d307d483444658b121192231c58908c511a62c48468860b0e04182430987020c22185c3810615131e1d584c686af0dfc1ab435186fe0d421a7c37f069d08860f88220844707c411142cf83ea0b3a169c1f505a5133e1d584ce89930eac264421d83e208721e6c3a7079914362c3850c8a17161c28545098b0e1422181c38106050c1e1c0830685af07d416b42d183ea0b4216ac1f505a909c60f98270879f0e9c1e743cb874e0f2a1e3c3a7078d0f261d383c8882b0ea420a44178752105a266c3ab099914162c385048a0f161c283439586fa0e522cbc5830b2d151e2c285468a8716142a145418b0a15022a2c5850a8916562c185948b27160c2c945998b06166289bc3a7226d447e1d5911e86e3079c1b850938b0e424a85bc1f5216d42761c0909c8fdf012c3f751418c7219aa3b4c8310ed10a6e10e82210bca0a6a89fc29701b2034403e478790621e1a3d5c8310f5544f602e81d4a27718e4332513982e20672043c17b010d0a5638d829503a944de03285eb079d44d606c80d5005544ce1c180d1210d44c60b586b5095a14b2897c6bd06a10ee602283b8a25b18d431985c6a25705bc05c819ca2530ea430685c686a70dfc1a9478f8f761e3a893c11f0999449600b801f00f9448e88e912180b2088288fc5850b0e131a88ec5e90bca1c6a88dc26306a1132e1d5811f0995446635e8352a17b1cb485e51178756132a3a9c8070ea50a3e063828e86ab0dfc1aa511586fe1af41aa511382e2068a888c1e5017e042a14ec38305390e4e1be81e707250976045825ca21f0a64886c6410c7a171a885c08b04c10e6e39e839a9d1f3a3c8858e83084a3a7a885ce8f2216108c743510b88523a3e7498e8f087639f2884c7070dfa1ab2883cc031816153c60351058e3e1b52881c42b084e40aa880c03b21ff173c1d847cf900e1f3a3b3c8070ecd43f62da85b70d911d3e2f5874e872f0df439e81ef072d43ee39e81ef073143e6317837b0556031c14650f78e3e1ac430985550dae1964412c839107620921b8c37121eb1cc41cc50f38e460e32878c57b0e4a12542c650ef83d60e6282bc0b920ae017401546b78d6e1cac38d50ed874e16242c383ce8b371cf42cd50eb811e097a3cfc26504ce105a087c8330f3d042608781bd021126ae15282af1355166e2c181ef0b3543a62e386850c51439e09484ce85eb0de417a50e58a1e145c53550c586ea4312871c2f90e9d438604b8412a1bf161c839802b02da075286ec7bd0f23211c3c846b78d721adc2e350db9e0208ac6f250d98c0a191210fc1f1043d434e04b84148e9f07c43a74f799f0e10947bc4e9986fa1cdc193839a9d1b3a3481190d320293a367468427084a3a62746d03f087e3a3286bc37d0735435635d856d0dd9434e21684251cfd434631782a50cb5119e2c480dd08cd433e04b8416a19b4334811843d1d31433621d84411cfd432e74a904b087e407a864c57b03c643142c690c78f8a20464098810a18b078c1c850c3808e046c01550c18d6a05ac19d50bf86fe1b1485ec6330e3542ee2c185710b2d42e62c2837f0d8e1c6a1dbc04b076d42de341812905a542d606890b383d604120d3c6730d32171a0d2c1a50372069a858c113027d42be1908319171542b62e681fc8ea31de441a8750a15703fc04046698c7219a2854c6bd0e35429e40f877aa14b08ec0fd50a38b6216ac1e550a1807207fa84fc5f50c2d207e417881ea13b1a9c0ac83068fa71f4c41987caa1370064008807ea133009400883b6a12f00ec2e981faa12b1a0436382d4a1271a9c0ac85088efb04fc3b2c77d10461d92848c0b1211f1f4c4198754a11b01241db508b8c6e19a2844c1bd03760a743878308a10f18e414e40878d76150a042c087001e0212842c5830b3519b61d490848ccf199c380866ca10b18340508414a1071b141a8411b823604640ea5081874a175c1db44678c86119a83fc3830535418e2c4864308d5415e0bf81890172075408c81f1005605fc0c490568f4307d48314005800a00043d0507d8b12119a40dc8330fa51fbe1d2907c8f1320cc3c447458e8a1fba3a0c74110351e862fa84068f0b1e1441a87a08e931d243c6507d8bb213d41dc429787060a5a3ecc3a5076d1d263a487d88f171e1441a878a8f0720cc3c1507b83ba15ec245806f0b1a41e607a9077901e1d76414875ca0eb079405d819ea0e7054c0ab802aa0e305540a8802aa0df161406980cf005613042a185410c1210521ccc37d073141b635d81730a8541ae06382a701e51d3e0328220871f0dd41c7474d8c5e1224392857d018e07842c68809101e1d3c3a687f70eba209c29780f1085a1962834c11d05a5419e03c807b00554196328864f1fc9418e08e867905a541868308fdd087e3f2a830c42d084e3f527b0c43f1fd123660de81c5034521d61f88ff090ab2154495885f0556231242ac85511b20a9c43a49a985520acc4d4464b9ec2193c3258f5e9ec33d84328900aa0bb417482fc485091e11e45f5505da0b6301c24889eea0b7120c243846f13ed215615482b310a9416602e905780c2075282ac0490775414e019803d00723662828c1e30719) (ReplayFast.packedGroup 6 0xdfc0b881d4a45f05c41aa47e9829e1fa2916c18b023548ae19e838f24531ed43df51cb86d6472a8a8c1e322a145ce35a9172a23305c488c5227a0ee03c288ac17122291e7e32190f301ba0a743cf821104260f3423551dd8e4a07848ee47718ee203c2912c4bd0a1148263219208a4470a5c0e5830a8e7b1cf42cb522186da43ea90fc6b10dad48761558658a437010c03f521982a20c0a90bc7e5101d05b60b68143033d485615e90c09033053c40c5213823a0b3a908c1590a1520662bf83770d2a0af417a87af8f5e20628b5c72122d5483e89a829ca41b1c1c2a1520b87560ea42a0520981ba0a723f4c69505e91db63b687e8a40f1dbc3f45205838a41f2901c32521ae480637f870123f147fe132907ea3fb080412b8298a3f707142a251f7841e0a6414b870f23ed47e6107829d23ef072c18451f584c643ce06e90f2a3e7019c1008252a3e309dc33451a383d2468a8f7c6c504d60d528ddc37f237547b602190cb005547ae0e2810ca3d301141da51e78bce0f328a6c1e32299479608e81469ef33de47b34dcd9c5608b46e651e38b1a41dc8d451e18ff2202a8efc0c901e1477631680c92191459e3979166a3b71ce484251d98e1245e28ebc73b21dd454e3979152a3ab05b40b79066a22b098c88a51d38176437a8e8c16d02de00aa87ac1eb21e9473e0b981a28ee31d743b851cd8bde01cc3b051cb82e244528e4c16d028606828e3c6ff0e0e1bb28e2c7591041470e7288e4b0846393a8e0c4271edd46fe34f871aa37b18c422651bb8d820d4c33ec67d0e3546e60f391b78e760e628dac631051946ce3a08778a34f05c48d351b180b601fa8d7d1af087a10ac7b251af9ed6109c7bd51ad8d8a0d528d5c0c70c5e43228d4c0c7054e03c2868c80f104e1d7440487910562031c31790d1051e08d407951a784c646968bc870906a9468e39c8598a3431c8c1c7919f8dae467641187bea337083c18481cb210d46660699110a32f01c4079465d818606c432e50eb8e4a43ac878519580920ed28c9c7810fa11d6e3c8875aa32315942cb518f8d6a0fec297460f84ce183a8c6d0710611462e065844e8b2711b42c951898d8e151a8c3c6230b8d461605e80b70055460e24a82b32299452e316914aa303032422783e30cb545fe15380c722fb0e3c8ab80f0a2f703448bcc26320fd3e1e13c8f86a2ef44c432c517582d61ad419e517382d614ba8b8c27104fd45be0689110a2db016410f516ba1d616328b4c5d70765459e0f485730b3145960b98544a2c718b422651618bd60f328afc1c5020d4576358852ea2b71eec42046ef82fa1b1c2a2465d867a095c83f46578cba1bbc32b51598e4e0e3a8abc75f0f894556068907ea2a715cc88751518e520e3a8a7c62b08d543fe06890fea29b1ca41c790c7a18e16328a5c0c908994526413865aa28f18b41df844ea2631f1c416512383da165a88dc1ed2109443e0f48596a207432c04051018b1a204441550ff8c7241fa879c64320fd1d8607987610cb51f363a287cca1d71b5c411880a87370df41cd50e98eea2022866c1e721ad432e02a805703a941e624a907921e1205e0db8816a19303c432c87618ec220b285ec0c901e542ae31b866aa14b18e414c508982521a0c16a5057808e415a837c0cd20dd0a561c18294a0d71754874474d8a9a1d3214dc1f1053541461c1910e935707c4891484d86ea4322425d0cd219521262be9130908f10b48814845887e440241dc6b921790a3e1bd828e90730e0c88d4835856226aa419c37521e520c61ce90fe905f17ec875479f87521e7a414c1bf2111204e02090aa900f1734852439186ea0e42146c37b0519102e1d0840a8ffb077c835458d8af6163217bc37905ed101e1d0840685e70de4179433986ee0ce23e4c37520a10e361ba838c87170dd41c5438986ea0e221d8c39d076112e61d184b8896f0e8c25b452f8afa14ba226c58108991dbe3e4876e8f8f1f243e347af8f921eba3b6c7c90ed91d863e48760836f204c0db47e790261f9a3ddc8130ff91d7e409875e8ed7204c3b5400d8f7600323c0c7bb0f011d663dd87588e8f201c3a34805900e20123abc8070ead1fc640387f0904f20a441347e590521f923cac8290f291e9641887a4904720ec41c47f990761fe23eec83b0fb91ed641d87b48eeb211c3ba474b908e1d2a3fbc8470fed1f7e42387de8f67211c3d947a7908e1e9a3fac8230fe91f5641787d48f3b20bc3ce47f3906a1fca3d8c8350f611e6e41a879a8b5320cc2d4473f90661cfa3f5c8330fd51bee42486fa9033213437d481790961bea3bac8450df516a640b85a88ee720642d441b78ee606da3b8c771036d1dbe3ba81b68e971dbc0db400d8e9600323a3c74700191d0e3a1800c8e7f1cfc0065145809613c41dd433b86ee0cea19ec377067914b62be852c8897160422544518b021142224c5810891113e2c0844e880b0e84202440987421022201c3a1080512ee1d184ba810f1614043512f86fe44ba1dcc3a507710e6e0f7839aa24307c48905055874a4152894c1f3225144661bf9118a24f0eac89350e38bd6438a878c1e121e1431639490c4a1c30ea487050e78d06439a867c3a9219d42862e890a0a17707a485d514380b6428a84ac1f5212943061bb90c0a1a70ea486943b7874a0eda846c3a52119421e1c19086a107)) (q (ReplayFast.packedGroup 6 0xec43e887810c2a33022d0c5a10c2b0b7c30a47858ba600fc26881ff0efe1d9c3e783b10b42137408986151a11168664b843b193d1376268813e840f081493f820685871df40ff420799ee321c16b92d905be00f40fb811309a21df2102c4dd040a081a12dc10f0eed096612c877703fa16842ce82c50f0a082a12cc783021e4b82103cc6324fe33dc64382df0706081c57f827319864b4c16b4207990e13840cd8d3c840b137493f825918aa138c93f8c5f040a316c08982df0ba600fc1ce82d706fe0e041c18b43169e2bfc161820303fa1ddc3c08206840b044c16f84e305ae0dfc1c0838316862d3c1028afe84b3096426f825909c633d212cc27304b631f41398cbf05be174c01f827903fe333c3bf87cf076210ec0cd8cca840b09642e9803f073a080c10290ac84b7318413c8c9f1a12174c01f82df073a096a630c5d3007e3184660877f0f9e0ec421d8cf58336325a272c11709c933062e9803f05ae07ec1168c9a98c3174c01f839d0336185416f825b83fe096c3bb46158ba600fc16b8d0108760ec43e8878103f608b468244e58ce212ea26ed27f0c2a33d46898c8518c200fc2e982df0ee61dfc3e784dd1a4a1394418842525b63462272c4e31909137601f85d319ea321416f87730eee0e749688cc104b613742728d1d2526348266ac6e719071754348425b85ae0dfc1c0838316862d3c57f82c304b51dce16b81fd044e335230ac1bf038e18540ce420785ae0dfc1c18207040a1dcc39f85f3011209c230ad27f1906321c93f8cf705ba0b5c1bf83830c2a330c19892d315f1185601e82dd25a24afc6a485f30b5a16f466d85d103fe1dec40f86910d96185495bc64d1a8532f61f58d0498ff0a1c63f4c918ba600fc95b92d11922327c0ff84250efe1f3c1d84c8386fe4b949738c8305ba2d3c1988cbca5cf174c01f837f037e071c1be82e5169e2d5c1ae81ff16ee1dfc0d085730ece2dcc2908140a5cb4b942718c82a5cb0b7497284e319794a4e2ea9292997b174c01f8c7d256e4b4495f8c91193e17cc2d685bd084a07fc3bd881f197a1862972c2dd06620dfc1d78b4ca5c7184413e52e18416169416252df8f06083296ec77d03f94b6e95b827ca5b3089c66d425b840e096c2d452d7850e0ada95fc37f07064afa96ac45309454b4e1438cdaa5a30dfc1c18603257d429e29384088c2f429c30b4c3182c204f201acc31006a00bc6314c31987e00ec618478d8f1a1d5c94b52cf85560acc51252cd86fe0e0416752cb8116023466192b71a594ab6141827b0c0609c2130c78904c12bde2e685d31a850b5e16b92ad15ed4b262da8628a58f0acc1558b16a58b18048695287a50e2ab2961c00f0036051a960c2d1059e16dc00d8222a5730dfc1c0927d19ed4ab695c92ad1a854afe04a8270a57b066c13e52ada55a35661e98d58a577022c05652b9a55a0fac1ef8d26a56f0dfc1c192b58c1a4ace050827085af176416b52b185660aac58a50ad8e7e1ddc0fe4cfb93b226b415489ee991b16d420a4c45801e1f6216bcaf707660b5c3ec474d82d61ad43a647518ea207ea61ec581019606da61ac11305be42b216bc4d1255a0dfc1c08383001e004c016804b008a087411182250b6e0b5c61a8d59188a323467d85cd02260b7c0fd877f0ece057c09e4c35987a326c1f18c34987b0dfc1c082d709a20f8461e811305be1df40fb47f18fe21dfa957c7470efd4ab61c08383255717ac0328222a19f180486752a9811a1dfc3ab80b0a54f114c33652a580b60f32951c08f0bf61022950c08d016141562ec84ef20a94a7e3008628a53b17243268616a5372d6c1538b02a53347140585297811602c294ac021028d32f63658690995f17dc8854af7997a2bdc1f58caea52719dc373869095ef2bdc1279291808a4a3e2ec87d8a51b1de43a0877b103e1734326928ca15b04f43b290aca51b185c2d185f0a51717641d95289807a04f43b281fca5031c1438986ac995713b4653c11f028d328e51f8a3d0a9e290a57bc37f07022bdc93e8ca695ef0e041be9281070232ac1be8b3f155a0e0c6518af6a50701143ec4cab87020df41968caaa24f19dc8934caba5060df46559287a50e0c5418c8a34a50f284c18b8ab0a50b0e041be832ca50749fc653838106fa4a0616d832d1955328e1508ca2a4ff0dfc1c0927d8cf20b4293dc381070649e602c821ca43b18bc90e51db892e476a93bc361106549d61bb86b30ee90bd61ae814f0d2a0af418782f510661e9c3de517d8e4e077c159917ca4e7464c0fd526f8b6e0f2c937527183e607c414c526f898a1432936c7330cc919f6340867ca4d71acc36b51ff805644d48ff474d85561d32934c5d92119499e83f829d04ce084c2e3526583da12748ed52638c0618a28dec0cb2379498637f870f0cc9497e0be86c70a85497606680cf0055496e2b892598e6a443a92bd15707214956390854f0b19494e2a683fb08e240ea928c4a32109493e1b68398a3bf078423f91dea49b1a540a782f6a49707ac921c32b248549263d587b6a48f1e043b952458c262862921c73721ad4906920824104723d4a920cddb0476380291fd0730a15430e04a81f3218548f60ac850ca4771ac48b550199d1e211c80c843f2089049e093812303a948e60228082a46f12f4282523588d6127a919c1db06c21c8c18e838ca463) (ReplayFast.packedGroup 6 0x35dc272c583038207242c28bf117e6153c2728bf68e8b439c6b28d6b1a62136421e870b0e06160c2c2861117e22fcc2a792d917ed139637481a2801b003425cc0a5038207240cf43a3888200ec1d887d10eb24a82006c3b909a213d42768c51193a022c2728d831ad635041d185fb0b9600ec21383b10f961f443c487eb1a8e357468181170ce212e400685a909f2013c2d3c5db21da355a272c3b909a213d42768c51193a022c381871109ca359469885cb007610f41d887cb0fa21fac3c087450b4e1e3c3569097061a08b4529478f89da35941d184d10b0e162408b84b9001a13e402783c91a9d1d163f587890746022c6a38d5d19fe045c33884b9001a16a427c804f0bb643b46a744e58bf635c469d85271a121f6c3eb878f0e8a139467c8d471ab935c62fd842b0b9600ec1d887cb0fa2206c3c08d09100e33aa6aec679023a0b526a3c32f221532761f58cc498a313b427a85830b0e16146288d0f1a7634c46a08527108e3272687c3eb077132765fc8c010a2e29ba628c275014a07040e481a294a732dc6878cff147b0be43d047cd8f9a13923bec5d30ef90ee61dc8a531a8d0ee61dc8a3d09ea32740af929118a1348e82a81c103921fbc0ce43b994a6351c1dc87ef19390ee65298d470bb228f40af83b918a11f56375857689cf03fc25044c98b0e161427384c9223e006c2db90ec8e871d0c3ea8c5e9a23016c8764d078b0e16248584a5394a60f4c6ae4ca38dce160c2c284f30aed31de21383b095130ec48c9877c95032f4c61182a9166929ee2c285890142183420c4a778cf20b52529c5870b120fb41e4805b18a128f653b8583147a14545384a3d8b0a28f42c18a530d9615dc53b8a7b22c235c427784f31a8e32742138c770336348c1728515147d29ee2c18a3d0b0a294c36585771b2e2a042778d4694a7160c2c48a531b2e29ec6bf8a891502351c24f92e109412a26544868d14e92a265298a3d14ee16145448a6f14d612b48738d869513365c5408d47151235c4216905518ed2a262c285890826104400885ad07752a0696d84251ae129ee38a87030b0611b43318a7b14fe29c42398a9494ff11c423e8a7294f7160c2c48a7914c329a42448a7a94a716142c491611ae2294c5498a7d07f629d2529c6e7147b160c2c28d8f147a2a246c785830b0a28f438a8703038207242c48a530c2229840cf80bf21c219946b884a5085235fc5388a6908fa441a530ca531b1e161451e927306da29843918a7f19460d64186812d032a31dc688854f0ab21f2454087c109da13d43d28d871a8e0b9c27285cf00761f346834d119b1e49cc2c1819518ee294c2208a7094a7363c2c1858524e60db4530836706b229fc1868a531a222a42529c7230a9e1f2452987bf0d66208c3694a618b061614531854f14c149ce6c78a3d0e161c0c0e081c91a46068c3678d97194609dc1af836107320d54527523da33a1b4a544ca9315122a5a651c5830b0a328a51ec373147931a62c3858518d146d601f92730761341e21e83b0947b07040e48d23147a46d40d1804705ba341c08e868d028d46d60e081c9034134462aa8a709513153453a4a7f94fe28f66c785830b0a28fc51e854d146d29fe68882e105c60b6c6918c9d1a0e19e408e836705a929de2c185870b0a29fc5448a8b14ee363c2a7868d151d29de8da8d470b12161c53b8585151229b41fd92db1ae146d62778a7ea28b032c8da4bff8b0e16145fc854f17fd29fe2c185870b0a29fc8a28d8f247a30942a88bfaa47b363c2c385850aae152c5fc51458b0616142bb8587038207242c28589151229dc53692bf247a0fec63b8d971ae210fc1b984111a8e06742d6914494ff161c53f52e1a5c24b9e0e981c10bae4a0c972d08d02094b8638a87030cc94b6e2c2858921c2458463b843f1b2d4b661b986eca29345241c852d38e4e0e2a968c36d21dd45268a487c2a47b16242c38a770b0a2a248b0923ca57f16242c38a770b0a2a24870923d94da0fec6b851c383c61ca4358854f06c249dc8d9d19d0da946be17c832c823f161c2c2811ea1cf19dc88f411f823e1322634c3ab21cd3166634913718b145862c2858922bf180420850b180b60f22856c6c702fa0d52758d1af238538c67188eb1084e3ab2854c1f10499429e03291609a4b1ccc3564d218e5a42a268ec1b922bd3466029820c9a13023421590a68977169c25d4d018e1e198a667c4ab0a92333a67ac6bb0a7d333e29f852708562fc2665c5b704410b0e17282c29983180420a4cbf8c1a105a65ed1b303f5327e1b98282992f023421680ac992305cc2bb4c8782e6151a642c77703f531fe84982d298bf02342fa8c5e98fb0be41104c6189320f2a62fc42d080d316e17c82d298ab1a9c91e4b4f8b5a16ac22983cb0f0b006420a477d807e07fa3b9c0390066368230ac26902f20d3a12dc25b03fd16862e9803f03f5137611381fa840f0fac6394205a4fe08142688207007e174c26e85a118be315416f86148b4332f42d082dd05be32122d0ccbd0ba600fc26885a1190a1dcc089877c8b4332f42e9803f09a207fc3bf876721620b5c268837f0706324463e833118fe2be226ec2070ba600fc102927f0b42317c62a811305be13743b281fe8b43081c102927f04f2168230ac11305851686268819b0f0a168464f82df1a1116862e9803f0b42))) (q (q (ReplayFast.packedGroup 6 0x2792576caed0922123c24189ee95db2bb4505848513d92bb62498487180d2a26064847f089529ee5298c210a3e2a5a529c51b0a422a1a44ac0cb0c621142449c2a70712437414740cf83ca033c0ea43dd94a6224c44a83e307b9224e52988931c2e0f6c70c4a5394f6225452983dc94f7224c7094a53912a0fd480743dd87ba408244ac3e9112928f62ef820c912b0fbc1eb903287bb0fd41ee90109127224c71583d51c39224e1f383d11c4121361f783d71e391d46115875100ed081e1038c628f470b5c115822718751cf60e481c70e3319f416a47118b12034c0ea466f912622542e345dd8bba10ec2128ffa8bbb3fbc2148fe88b4b0af4173452b8c1a02842b684168a5318b406487c50f861d7c3f38827230203ca273c36f21e9133e31d85c689771c2483e44b98556031c24a922721e112c6394884c88330324240862d089d10060f7873c87ff027c29c841687fb00fc54443c183da127408542c58cee133a14dc05900fd096e33c8c5a839f00f496e413d8a4e12ec684411f87be013e1ff8d07023e345c0278d51027a16d42d585850b12073c07080ff180a338c00680370faa1dfc3ab852908224a0c13a8d4f1a56331c21392ba839f341c0278d510b061624250411f9a0e013c6a885830b12073c2738c04809f341c14d8d1719c61944381846d0e2a19ac65a813d0b6a013c2e681cf0476301420c8d4f023e14ac172825a823f0e842c385850b12047c62282c516da2dec5bf81f9080212c492342c585ba0b8425c8a3d186d0a6e6838ce30ca21c0c23687150cd632d409e85b50b0a08ec14d800d0a56301408f8199083231146ab8d4f0a4e2bb45bf821504921e8461b82db09710a6e6838cb50e0611b438a866b19c6016409e85b70e32074c12d82df05c612e461b82f904920b4419f829a84b719442c1858916da11dc5c141cf827a16dc2e6800d039e00f416184d121ce135c62241cf8b0e16140888115099e311209ec1cf027a12e20e7cd11196a0164027871503a6073c38882bb04b630dc18382210446089483f85cd05b629ec6a783a10782044c01e81fd0eee1dfc3b387570b4a311433885a9058a301404683fd0161169687384d118610f062e68225009e00342958c05023e311433882c594f6353c1d081f90eee16a42fa82771ac1096e6888cb516d2096c65a824900b2161c2c285cd05be00f4671823b03fa1ddc08782c50cde19c462284cf0026020a12dccb5078214aa027c5db0bbe17741fb8c391a2232d4027852b04b612e42d283c1186d096e2ed85df0bba0fdc61c813d94a6344412d404f8bbe17741fb8c39009e176c65a82df05c612e409e8c368b4b0b6c02744b98b0e162462342c585d20be467e81130589096e65a813d8492016463e404f8bba177c0278c4521ce13ac25c404f809e294c2ee85df0b3a16942ed85830b0e12e409e825b0a5613d45b9851716dd096e08a803d02be30e46838cb516d20ba417c8cfd04b60b1209ec4b9009e04f42ef85dd07ff0fdc61c413d94a617742ef85a50bb6341c65a8b690492016463e82e919fa045c16287a30ece0ffc01e813c89730fac25c404f8bba177c26890e7009e311426a84b8809f13442ee85df21ce311426b84d3001a013c82a8c04988f33f489b8ca8988b161c2c48cb9226e355261cc5870b12311c89b8c38986f161c2c48d0d226e32b2602c5870b1231625b4c2492241294e38187110d59047e276811e87ff1fbc29543fd8b0a16241ff83fd16d1172e2eb908c8a5714ac1dc44198b0a162404b84188a531c5438185830b12199424f40ab83c241e2006c00d22c2003453d80a504fd00361dc800d015600e46518a530faa1dfc3ab85291aee066404680b11a46172a294c3b90b9a00e43ea87790e8208ec3268c050a5217c2529c00d0156328c01c83b919ce33cc6028a5303323362602c42d2551294e0e0870306b20e6401c85cd03f64284112823f045a0b746698ca5235e33423eac039100d1d1624f8d368bf3127c6b142358bbe014411a820c8b97109c6a645a78b9a07ea055c00d015612d464583d5077112d62c1858509de1f5469140ab992600341dc8c8f0156172c64584b51942175c264c5870b1231141e444b58b12161c89b8c7b1a0e30dc0288235005e132464a808d0742169c2e485f5190a1cfc25a85a88b97323c1dc85870b120fbc1e4805b186d02ae0468549014a0ee42c181c1039216142c4819d06b21d1464585cb0076109c52984d10aea0ec46008be9180a1f2c3e8881b0eb2102405585f50bf211fc0f0916a94a7323c0e081c9014a06743a28c8b07720fbc61b805b21da16ac2db878f8dd61a423a2c5830b0a13bc3ea45a78b0e16242ef85dd18f644dc647452b87ee0f7c61b8d07191d14a62c385890bbe177465b91371a9d1396903844c8973161c2c485df0bba32cc89b8d2a896714ac29488168783010c12483a380b2020a027c5870b12177c2ee8cbb226e355a006c3b9001a12e43f7874507463504213803b0772172c8738d83011a0e842c385850b1213645f78bf117ca0ec425884b308021f2c39f85a9009e0f042d344d9a1ce13546c143a38e8a1c2c3c785cb09b2137c21590e7014a0e8c2728d8889b31364667478f8856439c052870b0b0607040e485851a76149c6678c010ab230141b981a28e8b439c0528d651ad634c421e84d90e8a) (ReplayFast.packedGroup 6 0x4d6c7ba83d31ed94d6e1ef83eb1ec54d469a88de907da3db29a8c3f707d6377a7b8c41f08623d921e8cf7126a23db41e88f749ee33d9c7b883d51f094d6638785e324f64be29abc1db11314d563938390a6a71c9c32c535187b60f9c7b146f38de60cf2083c1bb0396041a9a7c265016e09fa9a6c26302e20d9c1aa534b814a09ea9a4c49f22dd4c4e37385968fc71f8c8d3c7a50b4940661b990d49d1f156c2c641af8f7a1ecc0d791a6967b1c5c38a860704e24c4c04c81d4835f06bc19d4b1f967a0acc58f48479d1e40644238441087a40729a3c567221d456e391835d1946456c935534586be2e7a9a1c01503e2007403f824e96af147c5ab534183e609ea999c36126652c1e0dd8596934f2c1c4d3533f8ace459299ecb59054e2c0299dc09504f94b1e963933b17a12cf658f82a716794cee1538b32a673276c4fe82a9135d4cde2fe8628a66b09541268059139d26de4db89e2a6670d7c5d153318c4e171a994c8230da12c1e58382b326514c9699289e0a6074c6c015513d8e2e1c54981913d0445346668c858ca65f04a42664b07960e2e3a58fcbe305562c7a996c49509162f124e7c04100fd269e4e489a7139d2c1e1558b06988b1c84622532b90e60aa442e5329854e2c2a4d3c2a9134d4c9e99389a4a5374a6c15982ab15f54c9e4e282a913794c8e59382a7178926de4db82a9141d2c6658a8613163d26c658c932913612cde59b932296332c6415582a717ad4c9624489d8966f4c94159932696332c641598b36a6474c8c505532993ba0aa4502532597be0a9c59c52cfa64a4b3c4c182a912f54c9e1558b1aa64b29944c782a714594c8e4d982a913bd48ee384870f24754c863118666a63f108c21e8e90a63b1754314531b8e2e1c540909060a63309a40514e699fca39a421f8fd29cdb05e4736531783da034c24c810aa62b1c9c1c65313813a4bfa179c14b05e54c461548b30a61f178c1e75005a00a1934801530d884e3b92985c61322d54c2633c82d2a60f034c23253058e1209cc1a992fea60701849765301a6020fac1fb8e02a6033fc41f68e0ea5ff181c13852fd83ca02fc08252fba246127a97cc5e3078d348e0dd8d22a5e316ac978523fa4e648fa96dc1bb25b54bde13f828306ce09c297ac1f304fd4bce140835304e14bc62d68644a5db1c5c38487150e024bb2049c60508290246049809103a9017e02f83caa5df0af43f452eda23a088a8f5c1b923d535fe0e28356924307cc0fa89211afe240296cc1bb25b14bae0a4830aa5d3156c2a78b60a44707cc0f881f524454b8637486909a77178c69d52df803a0f2a96ec5b70b7a191296dc1cb02194b660e5810aa57f07c40fa8304a577422484944cf8c7e133a67fcfff19fe3fca949c1ef24854a36107832921b949ee284850502ae0f2a939c3ab074e1412937c1590616424c0fa83ab0d06171a901c3252406083c41452678082020a927c1f303e2345a926c0df03a9491e28f8bcea28f142c8a38504a477151c0e1850ca42f208c3f052118d660ce2903c84d1e3547fe11d82271b9d47760f2925d246146be11d82271e45431e39481db0ab6431c91951ab8ada45928d3c7a7234d46a62c6880d901a20243d591a78f660bcc1438338a3270564185518f80ce093a8c1c20f04991ebe1bc86950f5e49328c0c1b90a8545fe0f28710a28f054c26651278e52431c3e44c198a2e306288fc03f0761445608d815aa20f0d1c0ea50ed8932446a830c12503a939968308e6b1cc210947324831884a20c2873c3e1202143760ac8308a12f4b7c3bb5079803601fa837c36b0dd9346683b80ec8bc3178468c506d87c240ca6b0c1051ac204226dfcdbf05be37e2809cfc105be3bd2711d0131c460f4c70d501387da0f84809505ba0b636f23fbc7f71945419601e81faa0b70b7c6fb5057825213da73cc3cb01b20a5a738cd7100ca190c5b74e6d82ea419a6cbd0651fc219347ef4d8fa1120c2a6c4ca2115ca14745784d8795e214845104d7f82fa0d5a6b8c065043d353e0308d4e9acb19348114d6183da127a6aac7010e1e1ab26a8c0110032020a3c5c05900ae0c2a106c78b0419353e17e82209a8f31641964d3b88b201941e54d2383960412690c1eb21ad325e10783088167115433640af8eae325a000c0b3000202ba68bc0d1052d344614986449a1b39c42128e6c99ff109c73c4cfd837207140824cf982420b4a679c1e50339338e02d83ca99b3002c0584cd383e2415a668c1c520dd1d4601987508a53124c2944ccfa4e247fa663d10d24cd32ee15591aa9127077c44942c380720b0a65cc23b251932de2a7923a986b00f461a4cb589024772659c1df22fd26ae93d89aa8e7b049439e44b983c212e21fec5d307f932b601c81fa98ef00ec63b4ca986fe348261ec37b187932961b391a6994705ac8c74ca183be46a264ec479228d32560f09182992713a49494773807e1dca422c36922290e761ce88448f931ca43e44c8f89da449a645c58520d932160dc81c5021531f611b924098f7022c2fb825e98b31a9c9084c5183ce493a61cc56b1871311e1b38263215931162c69217089d30e625e8c3782e6150a618c1e90b29301603183c896ff070c0dd819e96f7006c0a9926e96df178c1e54b6d8e2e1c3c2c381570a162da602f81d493cb416c4f289ed08f62faa4f2c49108ee)) (q (ReplayFast.packedGroup 6 0x4f5e5008579097a150c0e181c727a64ff288dc57b0afe4f721cac32707292806500846d215528062c9857f0af64f7a2c9c59327de446c2b18a00a2374fbca08857f08da4f5c88d89f8a7af15fca0893ef17de03849eb53ef8b26503c23684e927dd504e0be86c706a55046268940fa5164f32a04c3a908da50249fa53f18e0e13fc9f8540d81a607440e5857908da1c6ca0683a7078615ec23693e10d7e17543318aeca81b143429d8462a8134f442ec9407a80e5022a05c99f091a2bc2a04cd3f08623642a03c42f086a352aa02c5d9077600542e354038c7e0f0c2345401980212148458c2ca7a30ea42ea93d0a7ff47c433b8673039a14229fec69b0e354fee2ec93cca7f317542ec93f91aea106c6a553f9883e10c469753f78b6e16ec1e193f482ef05dc01553f5899e118c234840d03964f042e353f387b20f9469444bb8386072c25d8546a7e3071422f8546984f141c28281cb0e1e11a2500c57f0afa280439c8c27090a2fe2500c57d0afe11b488d8a00a7df1a6c28481bb22ed467e8cf838ca7634ec42e353ed8d361422500ca01090e2fe29f5c73522354fa69418108a7cf41f40698a07090e30029f2c1cb0a194f8e246893aa3f7118c232870923f5481629f85410e1248128c4c17d23114f86437848712754f7e61493dd890a2fea9edd23b08c51afe35f86c30b8d4f660698468a7af121c4fc53d59802121461653d38e1e117428653d18c02171a9e7c1e5021510162c0857d08094f361f283f11a89100e2c0857d0bea100a202c08d080912de2be857f022a12da9e5c405103620029e4c5d7076d13c6278939a8e631cc41ca44dd8ba613729e3c7250b19449e0f19126a78b1a1434584cea7870e0434e871aa30f18748c352c78c7204ea843c2ad0e4e4b1a65fc0a1197d416624d80d1210e3cee03293c29e6b41641114dd39e6a3cec1f18dd2a78717ac1e54e2187a638829e0c6a30a153dee1e98de08cff3e3c7bd842d1ca119ee33f867b0e354efe06a907e856f1f5411d877b0f3a0ada8f8c6750ce61c6a24ec143028a44d21e0d0ff0e7212748f883c0a77b18c4101828ea77718e49dcc62524d94cc630f9330a4af077c92b4d8f8d4e363a92bd25701e54ede1599354a76b125c31b87390cd5348639b8d20a767103c23553b18046105a9d7c50100c60f3299cc69b0a150f0606883c0a58f18bc0638f02959f16ac2d7927b228e133400d83ca9327264c55489a1054e2b3a77ed2c7267108a677e823f04514be61e392f9275b179c38d5327a5364c9a4c9d3ad05660aa44c953ad953a0aac4cc53aba14e0a7432192f8a7531cd42cb53a7a4e200ac89a805905393c3611382371e190a7e0f8829e8103005400e8080a74b077c9b642c5858a13da9d1c1df071d1d960ef87270a520e3a09bc03d03fa1d9409b44c78cee131a96fc5bb25bd03b60ef80ed22ae0e329d0c5b700bd4e7e240917c9dfb3bf47a9539d9ed60fbc6f3539b80960ed29ccc3610e4646cc91953978c1210429cac2af0c5a11e432d52bb8e121bf4332522ba57642726c7c15918b2424c6b88d8e8f270294140428d8c963d6a0d4c7270c5e06a414681ab036248aa0d4c7930f221ed43de833d0352456208fc11f077145de39a908482831c9c8bb838a82771ccc33540038282000c09d52af8456014495781f6a72708e48d5539187f618b438f86130aaa1ac4329882b0f761f9c297938f836211329c6c29327014d7e392872117c52ce659c935ea51b17bc32b51cd9eda394c2138f7c9fbf3f341f58fde9a23181c688518b8d3a4a325bdc63123151a7e34f8b7aa357174465651198d7646aa86ec6a721b935c62f58d7086d70dac88c44b38afa12ca272c58109c93c0e24991cc845308a47814e718bca39c222cc45916dd3bf61168efca70b0abc1548a9e9d1b3d547a5843f1c9110867468421086210e420f8e7ca6f3107c7e551af81fe199a82fc0130036020a3c3c0ff0505091e12387870f813a4e302841088433a4c210843320393a4e743841b1d2540ce819900f07be4082819c3eb07a640ca23bd1af26f111be9c2905f08de11dc5f6538b802a0074041538980b62dba9c3c3d307d60f948194c199832307a9c2d05f08de301a609c48515e12c9e1508b2688df417c241846f18254e0e2eb9282a70301649b3537f8386150a9bed3771ebd4dee15082af16654de67c2822d1e014dde1168efea6c3197c08451ff81a2041260ccc19150a44062878a8c9833147460c4b39a6c20a841578b388cb31c9488086589b8347fc6e0535fa6be2b329baca2126e7285c1548a10a26344c49aa53718a262ba2688c5e51a214dbe50c8ac7062e2afa9b6d159226344c49a94087810e33028ffc23923fd4dae5518ac905522b92457c879115e145c45a4dc5a6d6371411f82291b9d37166e28e00a6d708f4120822b1e194da62e685d10ba640b29b3c5e5043d37161168dc49b834d9c6e08de8a6cf09041158f02a6cb08fc6f44dc1848208b46e05363854a28929b0cbdf054a2c6a9afcaf105522a9a791cf231bca3e141f78f669e473c8c1f383f51bbd3c8e6f483e91ed91d4602887509b9b3734241848f127d373649d848512dd2db67918dcc8a6b0f1c5b7935926be14d45b64f23848208ac79150d988ba4362981c1f526054d7e5b7935900361332997c683265d4d762e881fca6b7) (ReplayFast.packedGroup 6 0x3eec20a928308a637d41f08fae8a6319dc29884cc9a87455c0774d41862e0aa489844618b5a118269ec011008245c24d1cd3d13460acc5684d3d855e0ac44f14c7b850e31ea11ac287046934ce2988c8e9a5b0af47c94d27823e47c253fc587237d14be2d7862883570fec35a816b194614bc3fd81ab0fca1132234c1e708d103d61b583530d821a42077c0ef035603d2530ca61152a29c42398a7894c329fc5304d1381924e7a687c54d07f614be2c691e10a5d110e30884428e630dbc3984d0383d63a6267bc737073133b639b8c5099b716ac2db8690872b1cdc1ca4cc38562080c063862f051e1d6c0794c71864e1a743564c63922a244c015488f911e222c0154c4b886e10d47434c3f987e10cc21f904c987f40b421c9020964f180420b4b0b94b22e2c1898b54960744540ea4af98e0e14323a3c747158e2c541528bc48e8f4e145938ad88e7b10c439e46198b3a4bd230bc199050516762e085b30c510b062df85b10c510a7e0f9829e84bb07a48bb425998b235c486e422f87061ce431c871a841b1ccc19486ac84170e040a8906104131a7418341f7a3a20672057d12d0cc9014624b91a2806b49fc67b8cdb00a21d1c01a8d4906fe1c5c38283810706350c332864d16262c2c15e8b0280a3336c0288c6303ee0e0c1bf92b51a5a00d46a4842d0bea4adc05741f799b6089c16b40af8ba2185c8d54053815e1dfa028c0351a920e0c1bf92b51a5a17d405282731a2608140298cdb05ae089c93f8cf705ba00d46a485d103f21dec40f86190d9e0142029c42900a3065c69e4035806a336c1bf838300a21d1c301827704e2318c02982dd2571014e01c82d7044e07dc3bf875700720e0c1bf8747256a34b404680a901c2038c84d8c3e80a300d41bf838300a2330c95a860304ee34b41388c630742023463180390042336c16b8227259a33dc16e805303ee09643bb80090f060822029cc6319b60dfc1c182dd15f20b5c113803905ba07dc16092af187e014c070909a80a71dfc3ab80a880a30dfc1c1927f19ee0cc416e8af8806b336c16b8d1304ea330c3a38053187e0144117827918c600d42ce405399b6344c13a874719860b5c6a185df046209e463192cb00721f5410687770efe1dec02987890f061d5c3ce8d27105e09741058d2d18e2312c31280a901c2039c96a8d329897318c9658cdb04ea1d1c62580a901ce34cc229909b198131c613c8c6300724b2c1bf838107060df42d7862305a233dc15e929b0151312e07082b90c8e4a7a106ccc305ae1d1c113820c8e8f0b5c1438cc28e7b0eb44258433085e3a7a26cc11b0993010c0a343f583b6077c4c6434b86961cf21edc5f70c310e7e045873e873b0c4c4d3400d8b061624006839d07720e7c6ab8d0707ea312a1cfc3b9001a160c2c483db073b127c6bc400d801a343c6a080492155003667684c9189616142c4839d1a8200346b584110b5a4a0a006c00d0b9a0ee2006cc71011a1324625803903f61dfc6838d57073e0034681874700a6047a1cecc710072174c0fd877f0f9e136463b839d1ad5136626884d8873b0e748b08d92899313246ab83e3077113262648d831a8113262ec84c89b070fbc1dc4d03822a044c6814ced877208ec6764d039a0631a46c150ab8e2a1c0c8408664a12f12249e3459f8bae4a7a2cec08b041b425c2cf859d041a097a84bc1fb212e1ddc2d1878904bd425e84b81fa9b9b0db40d047b7a34e1eda68ecd7101ba3cea424c5531091309e0dd90d698231a6c2824a018d1e1a1c2e3463b8706190438d459383ca02fc0d144bba25a19aa083d3cd020e117e277928a820f11b4618810682ef05ec0bb4107a79a4a2c2bd845f0b024fec2bf8c0f0afa304423684bd09de2794941908d020e3474906922488d30db48db44618b7a1a4222fd3fb08be1bfc2c9927308da118425d84690e024fdc31d8dcd0b8e103483e80d315d918ee399845e8b27117c230857f0af6446c3998c288977117c39a845f0afa15ec39993d488d31a1ca0744618e6a117e23694110b26280422f86770ce6118423484bb0a1111a62be857b0d0e306a230c45f0cee28042bc846d27fe1174613445fa7f611b4500845f08d2164c2bc846121563732234c3ab07520e9c9ed4461899e4fdc9fa86bf0b8e103483e81d127e21c6a22fc45f1402164ca08857d0af215ec236896b183625a42748c2707864fec26785c70d3614240e581cd20fa182438d445f9402164c2be85790af611b422f896908c211a41e1845d27fe4f44a004469940211b42348677184d11a6236857d0b2615ec22f896b12d22804a088c1b0c76133c23481cb08c2309c9e084eb27a2501c600463b8bb24fca230c59308be15f4a08857b18361a1c2c9845f0c7615ec2be896912d6133c230463b8afa15ec9fc8c0088c315ec22f85930afa11b49f3445f9402164c236845f240a47ec1d58677097a13fc1e18461281a41f2230c63b280a4f3222fca010b2650442bc857b27a607140e8846108be47c4a0687070d46150c25e895328122fca9e9c40d1402164c2bd846d28064f4c33a93d722224f829ebc3a927f6171a9e9c57914024f4c2369403081a0ea42c994110af64f7c9ee85c70bb24f5ca038bf2a7bb164ca08857b27b94f7e2bc8a0127a611b4a018593282215ec9e893dda7ae254a9e9c6770a86070c0e393d323e1)))) (q (q (q (ReplayFast.packedGroup 6 0x39c468e93cf214e0afc79d90f30bd608040f88d07020605641c181d5246205642848383074e4224183826724911f462908a848f9f1c6c29d84cc8efb19dc36fc5d5220d11de35383831a0e016c9048b6f053a07140de80d12206011478d84a308ed1a9e00580848cf7114c660447787ca11da324d115162a0a8c4ec44cd8cf613322d1d3c1133512be39c910e869b0d9c89c42bf8bce1a9c952425f82f24c62056c35d24d501f62908a268017097c9e6807d00160df439b834d01fe1cdc1be84491a0e139c13f93c72639002e005807d0892097c9e680ff00b6116468380ad010648e402185a304fe09ec15f871b278e1b7c25745a380b6020c021923904be0d3415fc747040a109c01a40ad84be1922005c00b1a4201f4005844904be4dd42908b3901171cd4356400b80b602b415f93cd01fe002c74882bf279a03fc02d923907d639f2005c07d0016022c12f93cd01fe016c6a892390b460d3439b86498e6a4dd42d4c5211671168e1bf8035255a1f5413a8d73087e32e21a6cd5103e6112412f93cd01fe040c02d84591a0e1c6c305840704e20a0c1cc834d26f612be9ba8521167212648a186288893179c34d92a4880f182c1a282708117097c9e680ff00b635c41de923901160b0e39b92d081170c349ba827b06b2101c16182870115101e2368aa9153a19240ed93150f8a1f9c290840688130fac01a440788922a9c24c8aa085870fac78b408b87d63cda005c0e11ae2016c78f80832472010c80d8eed09ba174c3bf87570f9e022c79f80a90016101c21f904704ea3ff41d782c2880f138c1d8408b811602a203ecd7100b63c34056807d1ad60afe9e6805b08a60f2c2da8d51082902b6016808280fb35c49e680ff1c8e023407082bf1e36109c03e80ad0b46176c3aa8ce31036111420342bf80b648e203ec0ff1c8e023402d845901c2341c21380ad0eb21d5c3e8877f057e07cc1f582270efa174c03e83b11e260b5c35591f10d521c6c26a84df0c160d1436e8f251e4e14cc36442bf811a038421380ad0eae1dfc3ac87d10eaa31dc1f5881b0f12109c04683a1044e1df42e98ef90bf6442c2d48409065e0afc2578f0921123c9263bc5d318ed097e234825e9c8f089c11d8e4684bf016c9e68459093603fc12f4d67887a109c6b3425f80b60f2c2db87332162097c6b88d0720be349494293d50e354f5e2ad855715cd4f561968caf05aa0d241a1827aa79b341c02d93d5279a0df439b81eb24ce0e6464292d90e22097c85883cb16de16ac2db871b0dba1a44912836321f94f56399866b27a718dc9c448ad915a22ac2ab88b4a79b4fac6b88b390e8e120c23b852126e92a6e54d8ab0957b22e445182a911512ae618e831315792a6e55c82a915354f1e2fe85ff0e354f0656382a7153d4e462ac8adaa49b22a442882a711450246048924ca70b2ac44ca82a715354dee35e83a723761c6c2f39330a59316ac96452d58c8e446c159899aa4df1a9c93751a7a5aa469a902d20505620abc4c1533b8baa4c8e33b8690a34f2d6c8d389c4a5ab4b544de82b115614b5615782b31329283e50782ad17c54b3615789daa5970ab45ef5107a21a171c301907e86030c04883520da41a28825ecca670a2e2f6295cc69d256f1cac35652af8bfa180c8aa4c31832e30c28dfd209012646fa77ac4e31de94a6e15782ad13dd446e4ec911b158d49263558d652786349c0b986c89fb710947ed51bf8cda0a6251eca3d237e0c5c1898b5aa43b1474614520d931e0ab4532520592f2285c1598a20897f12fc8fdc15327d94786356872b0d21477633b84cc9acb1a1434585c68ca30db41c9464f8c9e19446b2464fa042193c8164c718e6e31c2527ca6706be293a8dfca41061e29928d3c2ad15712e3e3a7829c93fb27f45c78ae4a00b48243364b8f855a2f425a3c2b105662b22325c64b2009292e3848298947b2d1c525831d171d17de99189ee84bf179c34d83ce800f0a1c2fb8a3d000e097a61fcc3f1d4230fc8d38e96a32710c48c9439d873a4b3a8d3cc3f08623a128c9c41f203545c634e830aa2af4dec58b82a517a144c639984ba9d473a8c15182a113b53a8e58b82ad135d01f61dc805b074e0b9416e8ea31e12010c6ae87a1023a01f417d91dca1db02340564f1b8476089c78d4d6b8476089c78f49b58b7a35aa41ac83521da26d288dc2b11789445615682a1135943b615182a113c126d64da82ad16393c3611d8f0ca1574cec1414a5d99da2972830c62504f94136373931c9f6b1cd47d7c69b0d593e9e068829c9e5f034c31b849b20f93c1e23993909d3f1cd48764e878a4228d2412c48d2439195636888250ca932be35391928f1b1e346574d6b84ce41426a4c35f057a485492487e88a6313a42984c7b9a9210fc7a28e871e0e35ac3ea8d6b087e10e46a48fa9085a3e9c3bb878918f63cbc9538df49d0f35ac216843f1a923e9c21c8e871f513a660ea810301093a1e6c18df587be3e926c9c6090a6e105a6c1c4531e7535e665f90f3082535ae21f8d491f55026e04d84570825355e29b9396969f2d3c22987d9001e004464683ca9a933524008928e9a9335ac6ab8d490b5a16d4945842d08821f6400783e11af20f2c22984ef1f6935e62778fae9ad74a2c21c844109de3eea6abd28b088235242d684ef250637d26a4c5d9087210b4220845f1f6a) (ReplayFast.packedGroup 6 0x20ae219843f196d209648488e70a3222023c7c4d10b8616c43c7480983921c6a3a6c4f3028d196634e83048adf05c41a745698ba646d2232c73721dd118e92580828897496c348420d8d3a0832114cf0d04510b064a882c1125e15bc160892f12b20b04497844b0ad2248c23180a50782119449588c510be00a400f8025002e12e42a68c628897118c05284651256217c1e088c50a92112c25c892688c70b044978463124e15cc1e0846510aa0e941d48eb11229118e23182c1125e0eac32c8c8b124519661e088c508ca24ac42f854921e220243c890f904ae0b0449789150e9a472c481446388ca24ac160892f0ad2247c491861108c6152c32c4465858224bc23286598d1a246a232c2c1125e0dcc67a84d108c916661d383a911990b06160895088c70f04462862f0c8e217c42a81e1092a1962160c2c1089715c422542c1922a1b2c23184af12560b04309891f014a11b44ab89230aaa0f0446283a9208a0fec48c8889093224ac42f88550e3e2094622882a88c7255c49189150aaa07a436583a7075216648d1870112560b042318613206e24648258447208922261d383a90c6e125c231456f8e5e07b42cb856f0897246c28f88888783112c47183c1128602fc48f8cf58ae625424a1c44b11c60f044a18959a2a6249a4a1c9350896238c48c83c10c4a24ac316891522de11b43928d0e87830f04160844b11c6250c491892f078224ac49a8919074a0e9c1d489150c260fec783902f07aa40724a1c44b078245bc49a8957093d0f0622588e30782254248fc3a50752211c48a48e3817e11a41b6837105820a0a225cced08951ffe17f82208ff7079c67b47f78e1e0a623f2d07721e11dbe0f392428cd3109481d456987520eac67a44ad837a490a225c44b0c722562225c935123225642b489270896240c257891507560ea48c4892307f60e941d391790ae24d340e5891b0e0e143448f84ad075e405a225c44b0ad2249c2578958889715a4493885f122a250c2a48377126a246423a80c90b020e9c1d5895712460fec651816b0ff61ffc3b787e50292112c2838d188ad3256449a89190fee152442f891508ea07842b4892f0e421634405882307560ea433489232312238c4814d19877e247a471c73311c6184489d48e38d661b5c1af88e28ad319a449185850fee25641c1872d0d7615a438d891b0d36143c48f46698fee152442f81e1126a246448a847512b219a43088625125e219e39092550d621c76994880a8cd3217c0f0858b126a246448a847512b21c7425086688fef162c49a89190942219a38ec54d126a246438e86fd0b1a4d3440487f71205219e48a83a924a6219c4914c45874a0e9c81b83d720552566495885f126a2464316848101920e941d4891512b2249c25281e10e4a343c49782c10c26156c6228421204602941eb8d189a1f24d448c83ab191621144918903035715340d54959a2a62454497892b0c261c7c42f8919090203244ab89230d620fec2aa916326521f824abc56710cd254649385151212247a415c82b0ebe03ba4a1c1d9111124d632183a70752037423548e58d3a3492232c4af11ca1192484c69b24e5239628d851f1135233631b846290cf05cc90544659a3a06e40b8817312122544232893510ce255446691b71236189473e48cd90ce25542329153058224d2433c4651a3a05cc4a881711212219c48d837112b2391c1af88e490cf34740e288cd10ce119449a817312a205c448486b502ca35cc4a18958926b0e941d488471269250e308872903c20e9c1d48625126a255c2a6848d0566343c32c914f128523362328d1d02e625440b889090d6a07140b283a5074e0ea449a854d108e18446b5891b03c61ca46b989590c4a255c2448d0f128611ac31586430cb20aa44664d7386ba391a6b5d1d709ce0b0247bc1e306ba32da3b8c2a92299119668e817312a205c448481c502ca1dc44aa8465123623dc05f886691ef1ca40f186b511ee250c23f8d0f126923de1d383a908d6190c31b88cd12ae1d3449a4465a37234740e2877112aa05cc4a883a7075223dc232894324a624d247bc9571a3a071405f88670ee225540b8890902e625441d383a9126a12943a68d6a8ee302fc68e80a502e224240e2886721f6246c6b9846d0ee223dc4484d739ae60e9c1d49167234611944ac895712860d749cf477182ca077c0b8890906ee07146b9817312a215f40528771056612bc4ab4d73874e0ea406380c91ae539f63088959126a0b042aa915b00a2250a73ac5171cea1a6c4a748f7874e0eac0a5814d11ed39d628b9273129d39c606e90629a3b34744724e47874a0ea42a78e751fde3fec213893491ef23dc62a894e9ae7250c6b5d063119934762e185b10d22482c4a885c30052005c68e88f705a60dac48482bd1122051c18981a103ce07a448d895506b61f2491490c09a3b0e9c1d58c55129e00a400b8891028e06840f4851712a9341e2d585b7015d1a9e24486130cb10afe15f86a7010a31de399905922812dbe2908a66857f1a9c02d82bf153a034404242bf857e02123bed2d515b111de1598acc857f016c68e9267279e1a9c23b90a70e9e056415f85091e76016c1d38d0703e234749339317010601142f583831b063a643be8787030e211c554cad70a42286254ed20916de0a7223bc4770e9e021402d92670d4e)) (q (ReplayFast.packedGroup 6 0x32492b45c5857a01bc6f845b384c202b42b985c50b6621ba2e2c261015a15cc24a8481129116ce23e88628a53076c19087a686a3077c3938528853f07d40f9834f06a20714384829e889717142d9844a90a72384477835d11bd202e37e910e8d770d749d1457381ba190c14f4261815a493c93881f1241207cc8528297037a1c0492840ef8c224bd2056c0ef04c2234c0568549095d0986056854901de0984463855b0a9a236c468872d0c4a1aec3764261815a0dcc44488da815b195c46080ad06b20dcc46d88bd0d6609844618723236621f2056c657118203bc13088c303e620f442981df0ae6234c39488c709161634405882304fa184431280ad11b515ce00b88c704c2230c2e285b30b8216ec00a84af0ae215cc2b388cb0776236c46893b106ba121c1d78feb1fd2125c1fd88c881df235c07785c50b661a44448925b11a5224613088c311b622f41b0865711821acc43e87bf10464414444c55b118d21f613088c3246621f232bc1f503e60d9c2b7433b814a4bd2077c8d706760984461872706e6222442982b327461f143af865704c2230c15981f103e609ec05288c7091a463c077465784c2230c46b885305661c9c9d187c3104e07c40f988a304fa4ddc3088657091a231a444c37310790cee13088c303ea07cc1ac912f0676230241ec0bf26810cee1ad88bc84c30984444430583e64182130c897060a22fc4488261118217142d986cb0d66079c1b691b711ae1c7c44d86d3107a20dc3d287b3117a0af42d29215067604b4468869102ca15ac0d0489b8c26231a44bc305117e21f418988bc860b0c9c0fa81f1060a0c0c37f8c269123098446088bd06be22261b888da8d8f167413e426183ea07cc130417d82fa1b1a442c88509aa135c76148859d96138c7e7488183d215c40cf487b86560212438d0051a2d21ae32f866123e1217e45588b90c2622ea42ac6990bd90e2e39191b30715213642683e107e640c2426ce2907b2387a41ac63702751b1e0fa81f30d8e0d5a415c85910ba215c43b885b05ea21a2412c83513251fa67278f65087e3dfa3d8c9fd168e4b344ce477da2364a6c3be47a78e4e45223c7d20524191dc600b86870d1e331a294c529276d1d6e03892568cdf07842fdc49519751776399913a8b87372c6e783d51b9116fe903884d07c63c522dcc7fd0eb60a3a2d8c7b10ef116661f78f3c89f31a741844473a0523a14215901a878317747ff8ff3084640221d5c6370cc90ea60f280bf23fd09861b2856e80530ac4781401f8fce1eec23983fb271e457200bc909002e209400f925912bd007e00b92590b31005e48480170a2a007c4848599002d007e48487a7002f00a400b819b0f1e170c2d885bf0b7219bc00f82610a3e253a1d3c49f0952034c23540258e46495a00bc3a7002e00942cc43a78a2a005a1d2c3f120210e561df8b7a85830a0c13f836304e100963d380179212009400b86eb06da0b04130c54911ce15ac2fd40298fd2257a00bc0170a92007c2b8896712be24e4473802906c20ea44a2847105b6449a00bc2611212005c012801f11ce15ac2a485fb00531fec1604025929e170c2d885bf0b72147c337401f8b8616c42df85b90aea454c1d340178f4e0e54014801f004a005c49e8517111d0e563d383ab09f209843d383a50782145c44882610f4e0e9427c83c10a2e13e413083a51102170c014877105a60e54160836111411dc62798770878325d4475836107820b0446a839508ca079c92191b711fa226c43888b712e20764246806f198513e63d3857509f11e9e2b885190a2222421d2c7a71056109c1d2477185ca215227cc3ab12aa39d444843ab8a1e144c44d43a7929e257c28e866e874b0e941d383ab1fda13e47f345998a32226a1d4c935119e0e9c1d4859910d63cbc983896308da1dc22ccc935119e0a9c64a914d12c611b42cc482b874e0eac73784f91ce5209628a87e98b8616c42df85b90a4219ba3d3c3a707520eac7fa84f91ff11e3e87d82c084c324243c78261129e146444844638472089c6e1426184c20c34412801f0b72005c375885f10561e9c19582210fd2146423188b08fd3007c00b887b08c7370423191248f4f0d64160856b12b623e43f487a70f7a1f242b8896a91071ac439186d49057209413086eb0b8616c442f830d0b7e16e4444866f1142220c4158d4905820d8c4424889904a0984375830d11120db416048898a4a152441585fb0a2e15c44ba485f861a152419382c10ad617ec2b8885f1056228428b897490bf225c28b896a905715248e186b1273215c444d45fb8b8616c42df85b90cde256c4b386b127310986412878f0b8616c42df85b91056217c33785c300520b5419f832f074e06642fd8889118a23341308e6305c638e2466c3a707523b9c1718fd6918b3cc41718ea491130e941d38fc905c63b6a2fdc4f911120e941d483ab05c638fc7708eeb1d4e098604684270072174c2fd83b104c21f2a444c3a507560f4c7e7485f904a2224279885e911320ac2e185b10b7e16e4337485f874e0eac42a82e31f2e13e47cd482b8a3220aa42ac3a707563af427c8eb8905720942a485c300520ea41d5882b05aa1a348c4896712b61ac49cc8365058120ae41283a510563e5417181991d6d20ae412835924b606642b5895f1272256c0ee857512ce20ac72b82e31c65) (ReplayFast.packedGroup 6 0x20466b80a500160a2417687250e4e12ca176c00b12521ca48a9896e851302b41448447066e0a2c19a81ab00160dec17684ad125223fc65982ef08da459c4b744ad801602b42fd90c908da12348b3893a888f07cc13e81f503e6002c8978905107a216c0d580ad0c22189448783710c5e0aac24693a512010a7e7d68c7b1cb106ae41e81aa84c3034c83e422b8ada164a0d5c30500160dc400591530b6602b414281ab06b623a442b88ed264e078c24a862f04564d54186826111ba0c5c43f41ab835616cc0fa81f3001644bc056885b121e237c48682a703be18bc24a822b26aa0c3c14f41ab8b6607d40f9800b225e02b41428825088e216c48788df121a077c31781ab092a08ac9aa44478b6602b40f9835b11d2215c4768447095916ce0f9800b015a2174494934104fa02943089153124a15ce392866e8967454c49244ad83c64d0413e80a509590a9605682a1054a24a2178c7970f2a06dc17886fa888f1c944764305860a002a177c57b015a0dec0fa81f10e5245443e287bd036e0bbc3ba429f8a8a23c2115c7c3104e1f143af80ad03e64d4c14f8ca081d71abc35886b31241014635786b10d6630e4485400b8016014485480eb11de4d04052865712220d6c115844b12e503ae259865701d60d8442940eba6821c8c18681f304fa184407586b30da6210c3e38447106503ae9a080bf0cae0294056885b1966112c075456f8e7242ea223c1df03b602fc4274051801612cc02884470cae24022a2c1f503e21512223c4b303ea07c422388f30a8b0ca432c44478966020415e88e0810302b40fa81f103e63cb47a182871e090146259892d0cae111c480400b896615140288081125a2404005844786be2382005d341096622a41fc80ad050a00740f8856f054a0a8c494885d1e5e245c11382391b8e002c4098f0f088e3c422b7c4b3115207c49be4081907a02042a284b3015a0dec14281f503e207cc45d88a70ae61c8c41e924d10a23bfc66b8f291e86031c0ef86bb05160cd43e287bd036e49d40a482f10d260c2c45244fd8a2e2592075c4fd121901462a280eb00a212cc454883d010307c4040405183e201442b9883d010302046e04051896616cc0f9934104fa3d6496290cf0b3a159c02842ef8d264baa075c545096603ac2b785b305de25cc1ae890c85df15bc17786950ab624441ad88ee8d2b25041ae890485df15bc0f9883d04f61ca40f180ad014a0bbc1ae84fd23c6216a177c0ad10ee250406382ee8ae722ec1ae88a68adf12cc0f988a9125a249439085c504f602b405f856f05462172075c4b3015a03ac454892d124a17142b982a3268202fc42e45c58ab6244a2b9c4b3125a1c840f9827b0adf02b405280bf1226217406381e105df122c913858c81d703ac4b99341014a08ae39480ad017e250443b848b196503ae25985b3015a07c439185730f8a1efc3af88230ade0bbc9a080a5017e171443780c703be03ac1158efe8b8b02b4013801d004600540f1855b10c2031c075806f111d0bbe17788b48b6702b414282a1107a49322b9c38f22a24d5a2b7c7230a8a07cc2b792e30dad15be05681f30d66229c48682a1229a09ec27ec0bf120a122c42d44518b021f7c93a874b09fa11422a2c1f503e615ba259c1f308d21b1a256c6110bf5118e1958392889b079c8e742ef8ab622aa14fc6110f2503be3f38b7a8187029407740ad815a07c40f98d17018509860fa81f10cb106ae18d835b114d053e27d88688187030c056857304c2171425240c3815a2244061924f0b66225c23f85c510e5030e4488463015a053c2b981f503e207cc9279271214a0a5c428870f0c561c2443980c3038a06f40e5922306ae490c392885d03c6216c42c857b03560a7c1b9887710ae20ac18791270a9e1564432922510d90a7e1bc81f503e207cc7d08f3305de3c420d5c85d10b6218c0f9835906ba4d0413e8877258a218488c81ab10d9053e0a78463015a49c4380829f18a222a214fc0ad1122053c14f83318a42221a14fc1f303e212b414b414f912215ec056857303e207cc14f814f06621d9493882970e1e18ac0619223102e23d2198c0ad11220a7c0a782b303ea07cc7a383311e55053e394857303e6225c2e2814f06b20d744bb934104fa49c4962893f0c5644640d5896c829f03240f081f103e649c414b870f0c561c240e281cb244623fc0a783171139053e39483750f92449c3e285490fce113c22683bd07f2142c2a2896112da1a540a784b2853f02b4448829f03ea07c40f99271214a0a5c3848d7f121d225e2b981f103e642944a5429f8ae607d4159829f229a1d94483817d128e153c1b5894c8ecb0acc3b2429f8ae607cc1ac829f120e4d0413e80a50c2232d2448c261015a15cc4a48463116a17144b7862d0b0207d40f881f3249e49c414b886f0b661c3c38480c3038a06f4911835711f6243440b92431249205e1bc81f503e207cc159872703be3d1c7958f0105df0cd4176c33705da0bbc40b45c583e207cc8524463815a07c40f990a5015a15cc927889108c616cc439847f1295118e0fa80ad24e21c240f981f1052e07141ab870f2446493c1128015227e436c2e282b110b6216442b82bd08c517160fa8873121e23fc44e85c511d92246056924f044a09840f881f3002a25bc43782b10b6644fc86d4889924a221c28b891c90fb))) (q (q (ReplayFast.packedGroup 6 0x145c20eca750a9e29ba11ac25d16cd013e238804f0b06162411a841d08461d1423a8471046a013c2c18589093e10ac20e84ba88eb11c402785830b12127c23f44718b0a16248b08471082108d602785830b1208d4698842f0bf108d602785830b12127c23f8d630b9610dc635404f8e2a1c0c33287150e0619ac02785890b0a11d42088583046a12cc6984235809e16242c2847508220ee42c1843d18d6128407f83ef1891013e211842b083a1c5438186650772160c2c484fd18ce34dc2508cdf01fe310c02782771989013e019880707c61ddc11a804e89fb160c2c485cb096631b225dc5cb18d911d623a85b50b8216f444744b3a5ce128211ac783046911d6381847488ff11fc21a84291ac511fe6bb841d1b0111d62d685c10b7a02ba238c5ad0b0a16248708413213211c46a6844118cd11c621d843d18f1112e34c86970e1e223c9364395876a0ecc00790a286f74c8425d436f8a9a425a19dc51b0a3e29c219ac55b224d0bc615382ad154d0bb66b88c5884bb4ba45b1855516f9053e3e188270e3e18bc24a814f0cb506be45a852110f105f62208f6e8187156c8a6408f8eaa4a5a040c08f0102002c056934310a20a841b6885c811f0204005934306da236a040d3430186023c27e873b010218dc43c866b092e148445a408f89fa020406181af10a222a4005835904ba22ec39193a30f7e208c04786110da61ac435988b302fa229a047c0ad00160d64047425d80160d6437486e52116125c45a914d0d1a22b2061c1af2686097427e88b910a2030c454425d86de4d0c0d784fd10a202b445c862f00160d6442f93a506da22a2011c1e101e1007600e855b0046227a0d7c46d04ba11b40408835035e21cc4b7848b127d06be0d7849527c506be437848910c102060d7808100160dcc22582ed126211fc49d42ed88ea122c4a441af90c60204176886f035e112a176c47110c106be431808108da218423882ec829f0aac0f080c70f8a1d7c1fb80f281d7496c0a340c3815a031c155862f00160d649d280c322f9023e19d8cb28103002c1b681af11ae002c1ac80ad0102218c437885d0b0218c43949151229a1f143de85490fce46f45bd83f911ba21dc2ac854f10ca21b40b9817d0a82216c25e814f24e902060058081011e03ac1b9897281d7002c0758373129903ae056800b06b245443e2875f0ffa1f9c075408f80160dcc496408181020bc404788f303e207d46578888811f1c840058359015a45448a68cb30f8a1ef42ad854f0ebe1f9c3c887fd126200bc05691bd228a023c84892a285e3002c1ac80ad03ea07c4492894911f61c8c65793a312ba1f143f383948103002c1ac80ad010224944a4872327461f143de875f0f221ff42598067116a080e0f8824e810302b40058359010245448a687c50ab61d7c3f387fd126203ae1f08b7a8103002c48b808106ce2402040c0ad0c6203ac39081e10af6031c1bd81f503e207cc04088a9040612cc77b8efb066a0bc2040c72103c21b2c2a280810b1915160f8880f0eba463c85e41af91ae002c1ac80ad03e2237c0d782a711b624941b3837303c2240449688e10d661c842a288f3057a09341868887029602048d441af801602b4437885d05420d9c1b9885110b621dc42b86b3035e151442c41af80160d64056830f057a06bc3e448df86da002a46ec37300150dbe1b7800a91b702b414282a32499235e00583730895186600583730c3123562ea92e0898313040a184f691a7018c5b448d18ab6425a467c813033d233644d819e9197080408f911c8f6f1edc90a48c981b600aa463c0c101721d2a233cd7108ce3cea029c0e30066014c9c948c58e3e184c90f41f985c207e2461c5630b2e06ec91246a78ab61a9a460c373034922fe2f193ac802f005c89846df802e1b7a45ec0171ac922de00b93309163005c68348ab802e483a452c0171369228e00b8a008d7f005c35f40af802e02ba0bbc01702ed07de00b81f68977005c25d48a1802e4e9a24ec0170939227600b91d29137005c8e84897802e4632448c0172789223e00b918690ff005c9814869802e39b2429c01723a9133e00b84ce909f005c6674843802e497241ec017198d20ae00b90c2902f005c8864813802e47b2404c01723091f7e00b912c8f5f005c8284797802e334a35bc0170d6d1e5600b906a8f27005c86f41a7802e069a3b2c01720e11d3600b8cd08e97005c839473d802e419a015c0170055171e00b85c6803f155431686130e3e1ac400f86fb90821b42363c35f24291aee2b384008d2b19b46bc8e93277d13f611281f127163702011c4fd12e50076013801d004600544478517126d1a4e34d8d248cdf1c243354659838e202232bc1f503e245c21a8c2b306a117ee39186ba8b8b010c3a642a5854a2af22d9c2d71a4d15b6236873c89bb00fc26e453583be421a259c2a32779025604a930487eb078c1fa44ad83be4eda117c583045d111e394935e866f041c69a4305820e35f2177c017050a02b489a428b8bc614d2144c57f0f5d06ae2f2913c81031714496400b860a20f40058371010202b40d582a7055624a20d5d32b015902060f9827d0c2209ec0d5800b015a07c47948eff05160204439885d10c20a249b6846d09120bb68b3886e8513002c0f1915310dd0206005808103c2077c259408183e206ac77f81f31e52) (ReplayFast.packedGroup 6 0x1ad488949438e121bb232cc1c70cb205c44a1423fa47a0e3a11eca9d047e08f47074a9d9f8e09046fd4a7f9c1e0f7c70248cb85ae232a53cc8a325150bb61768cae94571c8c369919d2465286e27593ec89b7002c0d181a50086226a01bc4db006d28060e180a30ec927f60ac8c0505fa21524edc3810eca00ac0ea81250615273647881d48383017c0e08183020926e64a38a62936b0fdc6f048d38b12234a1ecc4b524810e96819938707b20e924d9c3e507d635ea351c6a30bd926ae31c938093270dfc0ea4977801622f24bac6ff1a0125c620f8e9092db34342168f6092d73d7c6ee83ef1ead259e3b2865c92cb3d7c1208ddc92c731dc95549618d36056a4afd2611a49256e60a91bd1675256603d807910a6028c3c9495787e23db207bc0fd01ed255650f8515143903de07b811b0e79254651591bd14f1253e39a9122929b0a4c12546c186fe149c2a2c5450d81252e38981cd0a1525266c584231ad9251e28a8a5e913b214c0cf40b5816a22724a2c8690e9607524a1c73b0d9125063968664927b1a6411149398baa1d1434848f1803223c249bc1bf03a20412337c6fd0cdd0876341821c926b07940cf493191961b92497c10101f20752496c6a10a4d24ae1c1829920fe017448c48a180322282494c47f17e5249e2db911692470cb46aa48f591ea3b42490c72b0d6d247e31c8285015a0e0c399891d834e149a48dca230a422bca48cc8cb044107265ac81c914c5245e4ed8987062e273248ac5ff0d831b042e348a1801e2282489ca7f0d46171a488cfad05be3b92487c9bd12fa0c5c4dc490d88e2242e5e68bcf0a2e2972238c4710a3a144c5ea490983ba260a483c55922d524169868eee920738dc72184251c7524063cb83ca8d4b1a947718dbd07ae3ba2352c6a507de0f546db46a59b6a0f8c76d46a18d4a1a842e3471983021c6247fc285015a23f6320863d114523ee3958285015a1aa431d88bc91f3182429348f585be3e7a479c6a90d56149a478c02102b5140e031850291df37ec1f68fc291db1cf442180a28e0b1c1438b866491d723ac7f883df1fcd23ae1e983eb1fed239e3a58c048b33374c47385991ba9239e1ea83d71bad238e67e8cf28fff19b421045e98bd21ffa470c20105ae07543b286e49143006c45048df838a06f40d048dd832206140ea46b58d6a42e42bb48db80b63cec54e48d785c64a22469c15b03a90b3616685c6919f08ec11c8e0e917f069c2a748bb8dc21c2a45cc70b0b8d22ce124916c915b0be495548a99196088a453cd250baa069a44fc11d005522262ec84eb2645150e1ef8e4c82ef05dc2a1410b837e074408548878d7e14fa43cc01b139d21de15182ad15f521ce4d982a113bd21be01c90ec90db1a6c93d486b8cfa0b4a3b1c519185514f629e8658827b091c1c84037822a00dc09e8763027d219643282e305b63aea432cec905be3e62431c1750055140e28191e690c313ac94543d187a24e24791485f8cce21762e585d727d1216e7bc8f711efe106c7b7415182a204aa3a6c56b0e9905ee010817b212a151a137c3131a5905e6137817923492166397919090af174c88f468380c201740ea412982521a0c62d44c789d2131a428c50902a6051a41dc74b028a2dfa415c09d03a9204e20a84130c12150a403c89b03a91fae276933a8f9f09841e5400d801a234a3cbc00d117d1d7600688ce8e8b00344354091801a024239dc00d278d1c6e00687ce899b00342664301801a0c0238cc00d160518ee006863a89b3003426c420b801a082a38ac00d0e311c2e00691f08e07003497c46e5801a3cd235bc00d2785033e00680ce8d6b0034654467d801a19f234bc00d2459197600692308cb700344154127801a049a2fcc00d1025170600691ba8b1300348654295801a0a522c3c00d1075161600689aa8b0700343cb454f801a1ada2a2c00d217d046e006811a8a4f003438d41d5801a075225ac30d047a31f49b2447194c6143c52f43b9877211c4571851715bd11c628e93708773286c50e850f143d070600688d30795013e28a85211475003600683b907d60702006c04f096a0032228d2cf026a3bf20e9c97f061e260a09ec81b0fd604f20e4c313171907061ef85870b1234ac1fb90b11885047e1e485ec809f013c08f81c10b0e1a3423f41c1809e047c2c28470823f013c2c185c11786070408f85830af107062c1804f0b822f0c5b1854517560d6c2a78585180215240e081c90b12068c68f90e10bf1047e2c18585009e30042a28bab02d617045e183750a9e2d8c2c48beb0b0e2fec38a81d306e63024391865d20fe2c940658631023e149c228865a823f160c38a81d320fe2c946758cc9050e047a32ec58306e630241ad8585180205ac35a8257067a1ecc32dca710f7a48ca2fcc5271a3515162c1804f0bf22c942e08bc30a9e16146008549038207242c483670b26068c4f690e1054e151467545f98e164d322a7c583009e153c5e185c18e0631422bcc1db14e1153e634804f0b06153c5d58b630b0e16142bc8c090d1a131a2bcc35b06ea160c2c28c0102d61ad42c48beb0b0e2fec38a857914e205340ed92330f8a1ef40db8c3d0f661974592454f8e1607241b383528a8b149c67344fd93e2153c4f544bb9782153c5e344b395b6153c56a447fa1ca29b428e8bee88eb09247d3447197fe)) (q (ReplayFast.packedGroup 6 0x354419fc27f023e09c217dc0170ccd081e1a0834704f905ee00c821e823f09fc19f8282802f00741c0861d0e66047c05b81f5017a1d9431186a1002e197c497834b0a4d047e10381f50c3a229c08f801d0e660be489986230c3a18941c082fb26c219f435b871918924224364817b25590bee39981f50d8200746a8827b255a0d2416487df0d6d047e00e873305f60be431281f507021d349b086b70686070400d811e8e9b1ccc360801d0702417c00b865f03821ada00bc62303ea19e400b47199982457c01090948e0b4afc44b46c1841a00720d1c62517fd007600e81a30d3f42a41aac44b1a4907260e48355147e0c3c5244355862e0c745a242cd80160b341aa45a1824a075226dca59062a291a12fc61d114d068e00e81a312bd080e93086ac8347187400e8d25114e1a6c0f88229115d03d61b080f4824f0b3c34f82d081eb1c8c8cf401d987a0074312820306a6007605f801d01ea33f449b810903ca33cc0d183a925fa1e8427980cd08c224e495d92f281eb007461e828300f2002c03d8249226609ec301812701e9081e24d883481eb0a0c311800b03ca07dc26d8143023a008407a92ac824f21a463140a998422ecc1ae8bce803b02fc00e8733015249b489d81e506ce2cf2054cc3d0e66007467e89370c3a4d8412781f10402112c2d9852700a2320a044c723247a20ca028c36725fa1b243a6856b028a41d200ecc3d24ca0074044897325ea184444c83590656249447492330e46147c3df8953104614644ae836700a21b4a044cc3d049244cc03c9265003a1ccc195812708da126c08180fb01124aec382827f24da22c44808633114629e41b392ff0152008426440a994f6097c0548adf113a1524103425fa48e298a103c20704be4e64359851f1765097e5248a71150629541d782bd07be3eaa103c20724664e643e286b30fce2ec45bd8b10840f29245388a8314aa0ebc15e8fa4815328fc28f8b728113007461e8079024e040c24d807b24ca09d49c18853011206643f580a90e1a00d41038c3722be23b46b3816d0a1902a63998c3d08960cac124801d00f2049c24d810301f6197c05480890fd604b413a861108da44cc033835924ca0c34293811f0e321abc0a489590a0a0fe41de825f0d8216845ce8bb70fc6256a360cbc916362e845c687e311291686515872312a2485c369425f96b228fc5b58b0103b6058c3b688948153188c225873321721b048af885504be42c2044cc3d00f2049c9c18103044a03841b38853113a324c42e81cd040a00d493f803b02561cf404480a90eae1dfc2d0485d8cbe1874399844b0a4e1d14364856b1905049e399866f106a042c42f81268e53298c28c8bd48b8b14645fd450d86762fca00ecc3d003a18942868203a35e18941018b688a1b00741a9c62525ea2da2166c26b059a0d4a12fc07b06fe097c4a243dda556093a198c74b0a11007605f801c813b217c1ee401d803a0a0c00e8623013a042449b87450d220cc40f288e309e6444a198c09d26c2007449b88f30c4604243a2869119fa187436481e50ad6068a04ec623187a0074005844b0e66092403c807b270609ec198849b01f6040c32f809d06fe09a4360886903aa239c2f6409d803a30f413d824900f24e0c198810322664ab4010809d09b7136c2e28cf286631ccc41a866f0216049e48083a4803b02fc00e40b580f61cf43a581270a190076399801d21fe09d489d401d987a0074101801d187a0cac18680b482b7077452c40b588961ccc05a815b24da22c431988a31889056e084846d1a4624dc39983590b1618449b08527049e1abc4b1933917b226e40ee916b0ab6309a05ac7330896042424d846d126e0d6439487c90f7e208c0ad926d116218cc4518a5303ca02d419a8c2682b7348c49b873306b218449b08527049e1abc4b193390da61484621401d987a0cac186807910ba11b424d8a4d06624b7c1ac858b224e056c99c801c82b7152497a80270b76070c0ad869b24f61fac49a4a4d861a30f442e810301f611b43998a4d24da1c14458863306b2228c52d9127188b148428d8a5c94b701ec2a4889d0d2e051a526c30d187a0cac124885d0cbe4e0c225810301f6126c2368733149a296c1bf886903a9296e30e807906b2047c01a8a5b224e31ac42a933911463112635d0b127da0fac99d84e91b15296e01a8549113a081c3f5843d27da309a526c2750cbe184408180fb093611b403d806706b205240e181cd0a4e1d14357888f0bda0ef447380a3272e42e429b889d025a29342908a6714b6289439086d3242e2dea526c1e30e521f243e087bf0ed21e9441181630da6290c52685a514ad31a63128b6898cf319c6d184251b55319e21f84271c4d318e04e827098930d2413d4c458a2a146c5e64b3d9a462cf413f44cd824e133208fc61d0c46069c39985270e16235444786c9244a047a621c515151d1c76390871d0b19217639986670cd621749e983a4987b11a41964c278a2a14845364c158d364ada5ffd0a916d31cb438292611162161c45e4b478dd2002a59dc10301f60752489c9130a4d2c0e39988b095bf4c6c1674abd8d4a0b949804a9d834e1b64293489b86860b4204fc09f08251966341821e83830d0c38a40bb83ca002c05d80f911b102ee08281d50176226a0abc1730cb102d60e0850b0396348c0ab80b48d6b) (ReplayFast.packedGroup 6 0x9660c08cf680034a44000401d8dba1a42000c01d083602144d582591a4214c40004259a6b60074196837d0d561aa420d89ab010a040c02d845910bd007620d801d1356096429888c484b30964045c69d011509661c0841b13561aac12c831b02fa22ac20942599356021400e869d0d5614f482f841b04b21264858935a8a7b0e0408180fb18b20564849805b08b214f459d48ab9b26115435b441b803a02149c589ab020611b405b863b0e561b9c37486d91156165c87a8585093e482419686850c224adc114869927a2106a455c69d256e1db62ea86ab1252413498e85970d0a1b6449084cf093d1c66354832d06fa251229ec53d09991b1651b832116a9007638c89ab003a14c618d88e526b50c06942892d08aa104a00ec01d0e324d6c82f89ab010a42c424c82598eda24bc05dc7af07d602ea00ec71913561a6c00e831b02fa2394298401d8e32417c4d58085020603ec3628d211aaa000412c90dd213a29dc18091548003417c984801d13720002362c71926b61aac942869b271626ac0428103016e016c22c892d10be424c2748597093e0f0c45186c50c1643cc6c7485f8e9e0cb41cc88ab04fd1c66042868f0d1a18444d580fb08da02dc4d0929f266e4b242ff92af124a24b4690822908361adc12c8735254a217a20dc41b0e3238c41719286824b4c2433c81250242264c1684a4da24216142d585b70db61a42302c68f0d0e1aa42098605099e228c479885524f2257e7388d791b26257a0beca4d1c9605f47b54a4d949a10ec21e8e54949b3e3c21f8e50948b19d41a286dd0d921fa62b39258882b1a1c3478e71099e101c479431b882a1fa2188c31f06360c445224a498bca22524fec31f063629624dcceab05be3d024d5d29112ad2686346931c92e723e4348496386c64ad247cd2dd0e15181630288f892bf14ec27b495d95b2123c56b495b89864fb2165c2cb0615122ea05848b0912268231dc46126390a5631d8d4f0529246602c938d0d6e24624acc685102e22524abc953057e0e924a9c95312ae3d9a4a9c3e512a30fac7c249458e6e139c39d931c8c0f182c30388f2925f047c53b492da50a23ca24ac98514e61254538492987021a7439d474d8d561d32492c5b5255e45b2485c90b1fa60f4c7ec47958c021e52485c3df07d63f2201ec03f007923a67228c7b1e15239e37a91a091cb114c6468ce291c70e044964415882a470472a48cb8d0a22da361d36b167214749b98d888b9f189c44a4415884a173a209c093082a104c36188f28b9f10b472545bd84ce16f2000cf4b1c9200ec7aa85cf010a03840ff877f0eae0002452c0a1050111c623888a48b8b309c2e28a70918b0cec07c48b1977a2b4c1578bf488e3134423883b9055e22be4579101152922be289921c9157149c7d38406912f0ac444b48a59832242c15783b8913b455c9b5403d807200f471b489b893e32fc90492ff08d514c6285850502a614c220dca9f158e2b6450c841b157d2266301931c803b00749b742a58b0e0a9244bc2af13bd22563958a9c90bf4a7c91a485d902e0a7235ac2170d6916f610b85c6806f3d3c7248f4d1ea200dc755452f8b7a14ba41ec3fd1ed91ad614886b488ff24a423f8bfb0a2629c2417c82f05ca0b7475f482f9f460b7c76c47e386c202223d7ceb505be3d223b8cfb705be3bb23a4c82f0e924a8a3b6cb5f16c6145c51b474d8d521cec45147199e9a39242138f4a8dbf06ec0ce414f8566053a360c5870ee11ad62c386de8837076c20d41f7801607da32bc555118913062b584c08cab49c445545ad8b5a2292166c727059919262c3883c8b73161c3d745a38d02226a0bcc0d502f11206240914a8b0f493c04044db8c42186c00b80810b8d126e10088ca88cf1c7c32a441b8c5e35021b4c01726910d4e00b8d6086970acc9d24347854e16e2180c38106010b362f79394840f2b1c50c831d156506be31180170102223c3ef85ec82ab19242d140df81be0752066c0cd08623f6a066cfdd08363f8205ec175059902ee75682df1e8901467518050816f005c0424051959226741538aa2802f499400b401da15e136a00bc73300a2189400e869d0702161c00b86c12276199431a897706d202ec06680bd016e05540f88b6882ab0c2c6e081af0ec903361a9805081771e2c04ecd3d0105014605f8733003a055404e865f0d6e081c30e83811a4633f432b83470b6e014410392fd019a079400e869d002e348c1858347042e086c0aa809d0cbe1ccc1c088e301764ab427986b480a3014449c4347813a00741038d230cae0d2c0aa409d840e055430e801d0d3a005c39986c10cd6042496d863721a60c2c233809c840f055400e869d002e1ccc36083810f16499c103849b0cbe0d1c38c85b702ae27f459d4719803a1b0400b815527161a743c59267040e0d2e1c08745111d0d1e472801c868304045318b59063e2b3217dc31b063e299a103c01d0d3a1ccc00b86c10cd64b644d5830a82ab007400b87330d82199c95d913b0cca18cc10381cb02aa4bf40e180ff0106354497983671a79081e34e830b27024d9c02e92fc8203040418e831b143d040651f8321156d03e65f9852114d5005e17d8341002e00741c080f9016e07d405e876502020754103812514ed0d0600b87330cca44ec1a0811f03ca2cf21a0c733002e1b0489d86650c66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37e34182fd01bd16e68798f3b0b724e8414b4a3b8c2a251a519c20f049d23062ba88c08fef088c194821e833b07140de819c85971fdc1654a2d84020b5a372c24f06521b92269c4d31ed1287647f8298942b23fc177907e94233e341208de6940325740a38765023a0c2a165c5b9052e072c16582ee93673ac42e24417a15a185420b495f92be26cc1f589fd87ee385a4d9c95f20420fb471549ab949e0d6c1b08a568f431e8485b84f69193035c4644993a5f6128a043c08722bd1a8e1e186a2916f126c45b45118a22147c51d485d806a0fb41f58c4c87ff0ffc42e41418c5e050245dc8bb0a11257e1f983e507e238624aec01125292556051874a8d03484c8348681245d251e3b2830a928b38347f783ef200d15465b8854d16b9152e2a88b610a962d8a2abc6ff0aad24b65198a4306ba28d2492d0291d3a109c821491984ba2e12482c1730a81155e383870f122515462ab855116f9234e354841a91771c1c3878713122522c64d98034915f143c28e89889157109c21f90468c131824869489b8322061404845c1802e0eae1d586668a8f1afc2a344a195ae4e4456943ab875612822d9c99b0f16124456b426b8b8209ac2d9482b813220aa2d9c5c10b6521d600b808106a9074e0e9890e878f0f1c1e485b50f09055600b81548b9f1a642e7485d88ae0752425cacd06c22bca11fc723047d182e1a4860a900f156c38e479b8ad632fa3c5c4870906267a3bcc1cb1401136e45d86d90f2e136a38cc7190ef210f421f8fe28ef339ac21d8e668edb050c0bf800d00551ca63948521128d1cfe06080b90e091c667ea8fd108823982375c6eb12f109ae13585c68dd7285c1538a108dbf10fc6ef43158286213a188c311062903360668fd526f23f32361c45f224516c62eb85a0864717642d0840083fb0c8c2d881fc862b0c54943465d9ea60fdc6ed460b8c161b2232cc49b0cb10c2679d83088c0b0fdc70945038a0611aa2f2c01709410c2686e83c7180a179c18445cf8d360f322d9d1ad0b8d16a64aa85210a322ba218cc1db26a90c56455892486230c4418c8a35062a28c218cc32106322cfa2d0c4ef076501a6034873e8b0b148456642d5803a0b522b6d345178d14c61ad8361175d0c06355870b060113e616f8fbc88e30f9443a44159c820b7c72e44139f420b7c76b43a3909615b4625902b08723a0a1cdcbb322e6306a1cccbbd17ee0d845ae43018d9223ca162c8cb0bc62252160c61f0b9d0a96321930e8327070c36f41878326061c0ea423792ba120c6094001846e49a400042598b5202da11bc001010a03fc933805b074908a638088a0844f1a6c60892b7111104860c7818303a903ae1c0801d243102de9ba8229145a0a84532401d82421682000c00106fa00744d580852716354482f810304b217e204ec11b028d020e0f882fd100d000600e80430002417c27a81468003000400e804320be03aa000c01d0086000415f80b70106051c08c933908e1020e04e801d00860e8c041805709f2021400082bf016e007c11b409d80020afc00e80430106015c4d5808501f6040c32e80b7074635441968381167606040b9889b04f5007e47f8fa6803b4a4404289ab013a3544152810301c2000415f80b70e6a448c00e8399070a0e6c3758d030e3229342309369044e0b0414282b50f361de401e81fa803b027404282a50e6a26ac00082bf016e007c196801d046e35547d3401f810a0274152808b00020afc62c83811356417c6a8938b0932040c07080b70d521aac3b6841322464da43c3827f125e1bac303878b148a00ac48c802d044e007c44e851f26e9007e142933f03f61dec3ce82b9003e147c2888a1c803f22c456e8ae7003e2b82114c2af26c500762c2801d04521b643c34229840244842f2801d0b66320c3c3409d810a0a9416282290e6e26ac0818399003a000415f8415054a021411489ab00020afc39b830109ce1184081839906c6304499c933b00ae0272180c2a5058a08a439b89ab010a040c1cc801d00020afc1808415844e0ee200ec201224217942d9801c860302dc11489ab010a040c39b8399058a0a9400082bf182219dc482801da24216142d5801c84530b141528085065a355400082bf016e11c434d8c11256e19dc34885ab224208a47d386c2858b0a940428001057e02dc6818c5908e108de19682371e1a242c4559374854b496c04283011a42000415f80b70c0a02dc0008085060234841528383082a417c6a889ab020603ec15f85310f0e101c45788d3030e0b12298c0b700020c040428d21054a1a3c34389ab01f614c442e4237921608dc9434925942a0c3c50b4905a412127a20ac085016e26ac00083011a4203ec15f84150c0b2ce44858521046e4dd220ac0010d0e1a3c05b82a510ba205c2de907e880f05cc482430186021cdc0428d0306fa26ac07d8001057e02dc9c58d51093e1a3c3438605099e11aa113cf1b07d60f4c1138f1c860302dc00089ab057e021419683811aa2249424f82a5125a1e1c13f840706021052496c1030ed9249624f8643124924a630388a2924b127c4af88f2920b15ac49a49039d9e0b7c7ce48af98224ce4274883a91570c7c55c485f92062414216843f1db91b164578c1880033544000453d93fa1b12298c9251341106e39d89a080030004021905f028e020c02d84f526b5) (ReplayFast.packedGroup 6 0x56c2bc8bc282b7078c0ad4c0581fe09fa5ffc5691e952f6618b831d16811b5e39186d69527408c80a8429203d19a621d866892871c044a14979802e25e44cf80810e6616ec332863311462a4c4ce4979802e020439c86650c6a18cc451899d0a3e25e214dc04305350e761ce93269187158c25e88c30b2e1c1c8c04bc981b239c25dbc24924112ec6312805e8a170f0c2854b9d87d60fb47104af9973a37a2498ce7108d607140de81cb15f224c25d7cf49048237625d4c1c502552e8631f86be964f09a4a098b26973b057c75a41dd83ba28fc0ed8b5891530db414142ff8a4e0bfc454410d83da034c24c810c971b3a6c813842720812c7e2eb805e8bc7178c86c41dd83ba078c51a49b5963e0f7c4da4b818c9a0ae233ec01700bd182e33e860b0a4d2c965928eac96e3367463d8df896cf2d9c60f464b96ea2ddc3098b5c851b192c14648b98bb21aac30388b895d31e5c1e6492598ce2ba2239c925263e11ca5b3d311179d2d860f8806500552d1e7e088ab1cb92c9675a83ef1b5914e629c809e915722ac216901a92db017c13f41c792da33fa00ec1c7038a00749844ad984762b6258fcde9160f0f847ba4b0384e6348a53fca7f07ee2bd61f08ff690d70fd443549df87ea2bd40ec89de90ef2bc456b861315e504ae0e5812b11910a8643b82a08adb15ac0d245318a6215b257ac3f510d6298a574ce1b1c2a10b46d049098ba617347b644bb841e482212ec4bb0ab60972435c1e1121116fe2df886a9027204c2a04919978627b41538b2481cf039c4df4235846a246256ec57b0afe16046074ad9847238b255dc95526712ac624d8222955f3d6c1728eb29547069c95b4a0d94b229cc504c2b31309273635986b11751097625d854d17b908d611a825d0a9a2e02425c84b156d218e8b5912715a118561a7861510c526f61388c630132273227ec4fd140e26f44f644fd941213f24dec5551419269629385ed0d7d26560a1858290ef21dc9c242a1932a26f415089a481cf2a8c5aa40e595b2039c0724a098ab615345044aa3854e2bf245bcfbb05ba4002351caaf15760d74558463b8dce18ea344c6890db21b8445b4231a06238a41f19048800f08c4003422b82e608aa0e0c6fd038118fe31f86a292b7054c4ad45bb8b762c0a2d6c5870b59227e0fa889e92df020400b896e927f020400b893e91c307c447041c18e120702515c36114552a4e28e897892ab070c0e5895481d305140a1802a81cf03a40738da6860f1de41834551a65a4c922a5c54b0aa22dca529c20f21b9292615589d08b07080416b8582948b15345494a0f96ce2d541ae8b4c93471bfc58340bd85a602f4168495996ca26fc1598b5492a3007416748c18bae0edc460416f87e20fcc70740a382de028a49bc9f1178e0acc60548ed9f0a232e1fb8de4909f268c5078af4899f45a402f40e59bce039472843dd84220f72143c211109d042e427822280bf017c14384cf017e167455f8a5303a2042c53b849e912329642908bc28f9f062c0c085888ee7004c83c45fd84ca1cf22dfc37f059d017e02f82870bfa4c72273c26515b9116602d845880bf017c267805b050e175427392c9253e1f3a273c05f0002133c14380ff0baa01ec02d92c90b3a294c98e863b253e0f340e38603097e23b2267c4cf050e02044588a52899f0a1c58f42c59dc60b7c7d542878b7e0b143138287074a139c342849f168e133a143c717050d1866867827a8b7f0b1427382c500be000412485bf074a215407f8619119516fe34682870dce00d445883eb093e114c4a488c486a70fac6ac42c58102187c31383530e2e0b14040889109450d4e1a980810c3e189c25488b1058b0b141d2459992a23d9a273c1ed0ee50d4e04082c1037e1dca143c61f0c4e2d1c1624259878617120f5c2490001033e02d89ce80bf4d4457480e1019e0df41c284e703d61194195832704f209d46918cfd216a42cc388821d1b824b2402f8599126e0a1a067c959157e25642df8ae9019e09d413c835304b1033e067824e926f174c2e690e71c31033e194827919fa348c49b827506a64b24067822292b30dcc2dfcae9017e16fa3b9c72b2625170e5228bc28b7f2a8c2df827b0c062ba4005872b0b86413489145c395d224dc12c86270c0625622dfca4915d216fc67e89372592079437245bf87522ba2143c77303f61dec3ce82b5050e16fc2e1435381a243cc1a94077806601da5afc5b925552cf61f6901a96732ce41f68f7a93634ce428c89b09673377c1f08f6295d3257c5748b1f957e12a2588c3d51bdd2ba63748b1115d243ec9a8925b259e147c77e49b7963e26da2dcd0f30b712c4658880810706294a06cd3ab01b203741e44b1187060204313861f12b12c3e9ce8f8c8b7316e479d85ab1cf12ba6254895e8edb06243b64ae186da164a164c2c914752b7e80292b48827104c17282dd1d752b76177829687bb0a4c4274325864a0f7256ccf831d2a038c7144abfa4b618ea55cca85130e0acc52e4ab385662ef2551d31d0c0609ea524c00b1492093a45fc1f304260a4c45f4a9f849e2a7619492aa94f72d641598b82862b051418a4a778a5e4b242ea93d1266e11aa52dc0b914af03040154a5585f24b02529d2c90e9a18ea524c20105ae187c3138a491195293e85390932555293657f835b161d291659282a9180d)) (q (ReplayFast.packedGroup 6 0x44c9a58204812f095c089809704f5044e01a88c7022606646c5843d099204de26f856882270b5c01a8cef09ba1dfc3b38c9b118e49fc682811305be00d401d8137027d231e63988ab812e08123a9c6db0dc6126a2fbc0bf115e24d209cccd90271107e0398075130907fe216909e826f138c01a40778012110403b845f206901de0018009087211045a7845f209100260048e97086a117c74e400980062d3c74585d925060f846d440038bee109421680031d0a117c45540038bee109446388ab0006065c77182e503363fc2001c5f7084a231c20f90211156000c07f803500c1000e2e885f7084a231c70c803303fe107c81088ab0c22065c7718f6d1c321dfc3b3800309a21d4c11c815f09ae04dc8128009022201dc8ee80e107c2146c2b384a92022287c2ee850a918f4154455400382be000a455c5f7085210b474e842524d240a2435d1fb18fd17de30885f71d2222ac220845f208517de2fb9269203610ec8218d6d07da018471245f78bee40f407f8e2524d22cf205ec0bd243517de23685f7083e464c21a9055208517de2fb843912e117de2fb8e9681ef025c07b46738ba219ca05ec09701791c360ed8c128cd310c4334468983e21a2232dc0970cb506e6194800081af035c9d9401d837200722c5c9df0b1621aa115c3730455070638681c08f47188c58f46e5802e1e8a1c0c6e504a9020e1c08082860f4afc18342c980160b22192c32504a91db6023876c917f0e0c45f4807801628ea013c027140116f62ce8a768a172a7c12a4417a106105a26dc72d09b50dee0f985bc84b31c1c69280170b160cac435870d0dfa1cec04086750baa171c30886af06f6127c236880704b2142a335c531141d142e38386fd002e19d4040870d0e7617542e387071a4a1bf400b858b065621ac04086cb0e1a1c2435785ab0b6a336c335926d08da184438e88070a92309c24f92370a16068c64788c716fd230605f8898916302fc1b98898915f214c67e4899802e0a0c3d1827a910b1cd4356808b1279217631b849e90b718dc41cc01713c90f063f783c084a734441294821963e18a23d1c61f11311cc62e5805e8e4b0fcc1f88de887cf0f9c76c45d38b9a174c81047138e261c9c3918c0a8e272f1438f8bc68ddb03fc03046b988a6338a340c045236119ce2168c4c800b2074410881b0f0200142d34649844a000230cc4532589183e91d8c8708d61c1c9f245f7885a40f22bcc3c3182115d65d089128aaf26ac4964061939e015402b88dc80bb080416b805d00c223721e8c66b0c6e0f422aacb29054e2f1a2a6ccbf0c31107620e855b1489134e26f84d28a5733ec95885f68993089400087a2812f025c1a9d2852501025e11287ef006a132426884f30ad20fac458835310ba252404b88e4899328b426480bf0ee5140e15080171535131e5c18017138512ce4e7847f80b2318a1facbf717e22e9c5c98d4917dd0e760ef883287370e6c579855515ad0e6e2a684b286ef10b484f808d25310cce0b88681069d0bae478882a85b3225c505428da3b220e2123c07503b61c9c2f7824718250a06850877f0eae00e4950426ba6b6338c9a841dd8e7242140df85b1002e0204311861d034e19bc29381c78c6a18dc1d28ce312bd068e2ab8504825749bc19640cd81fe033a05ec17f03121622055c91315d1026e60a80ab017e026c398861f01e20dcc0059153256e1bfc38791c7203215242ba8185032e131c23f890d110a1a2c34c83f504d602f44ba80cd0d8a0fe43938d9718f61f1440887bb212e0e6a05ed153015602fc05e8875094902f695b86ff0e1e0dcc30f91c70d1602ac0c2800b0d321c1c3398921017a026c0609019098e03c40cb8713025623742818453121503561598d43095902ae30f8c9e81370dcc39892b90d0a1a2c30785b50d7202f41b5872b0c3e1bb42a4831101aa1a348a981c9034628f439290190af603c404d82810a560a3423680ab038e0c6c1c3839d05b207745a58afb167e16341bb83330c5e0bac874439d968e19347dc8e5f084e3eb2055cb0b17b215e415480ab22990a36146842116162f64055ca3706b6294204dc5490b6a02f451e81c90622002c05280bf018202e40c28191032e0e74324885b12a60e7451e81c90622026c7d788e104a6019c05588af122d216e2da885b094a3ebc263812b11c20932324cb0b17b215e425c89848c1f1a2c46040d58d0a1a2c32480d506e6002c40b872b203235e455186b90c1d322e284800b118e064a313c46d08de4664576461f8c4a03c402f861f0c4e23061b9800b154503c64609269193d008e078802313bd31f6172932698f70fd41c8445188a24c9a460c8c122d131e63d8851f0f1d31de1ad92149183172c460421d93ce12445f940df81be0872636c071133531ae35e906e98cf2ef45d3835b16b92fe62bf857d17f1024600d809098c709340004c4d80724aa46564c4b807200cc6cd4c45844a00041ec43dba52e47141ed409fa1c2027c0cf45038396140a516ca2d049d258667e88530001252e35b8960899b14144a584cd0a4d1796711892507c20fb4806842d1cf5133629984cc8adf127c2b784a2893f179424f4c438402482261ec3fb0901306634e91f898270abc1908390981f000408448a980be22a2013c015004e051a29ed38300bd081e29e82068af32c2418b8a2682b7) (ReplayFast.packedGroup 6 0x5c3218d11049905d62c3826322f6345c384820104220bcc15d835710d205d44048cfc84df1f043de87ab0f661bcc17b40eb81d6274a125c0350b0e177439986390e16223c109824c845300d42ee86230b0e112c31c87330a4e098c48a8213214906de01a87a3266e23ca075c2b31759039e10b807d0652083c34e8829233603ac0734153842e492c10b832b036e039a075c0d10b0e47dc10780eb04ca3e9c39e894c829328dc1878a46824f00d403e80e701a2085c2c3812725fa45bc1b4807b10a62cec321828702a61712093d25b00fa085c07381270ede034497e916f23d2126446d8149121605365ec8b0a829329645238a37061e242a093c21703ca01f4068858723ee083c10585fd0741039e32880e712b104765c582b31731039e6aa8035042e01f4073820f23ee480414e82630396092c18187730e29039e0738359141a01f41cf811d013624dc0a489ef13b2272c4e981db024e4c520a4c09b126e04741cf80e706b2283403e828503b205241598b8b173e0af40a6820105e61eb43d487e70f6a484490a819384ae1d248798481177505361268216829301f45e28b99175a49dc093c2bd0f821ef43d587b305e647f4908411d86ce039e0a68383141a076410b807d013624dc114811d0566039c38787090c864d345d6814917320bd4137812717f905261078c970e7e0ccc021819281cf283408e831d013624dc0a681d924ee1f043b482b304520e0c03e85871142039c089813506f60f042908c0681cf01f44508067025a010c18a816323ca05240a580e6823b08a41c18a0d042e01f41988043078e0a241438119023a02547c98209173e0af45c543c7842e01f43878709269a2e7c1998b8b242609ba199c20f23ee09943824331845205341c18a0d00fa161c089813506f623f403e858711420f045e1932d051212a47e24289842e01f460c8b0a8453026c49b8713042e01f42c383610cd62f141318ca5012a05e49a690f323ee0ccc0ce90b70e0e1abc3848bbb073e2e2c06082990c5a0cc41008289177d05364ec814d06c2026c4f8414d941a05341c1806713b20c740ed89ef0e4e01f41c687c10ed2058c096813506f608a429089ec8453161c1e082292175053610b807d029605344e58a5313d10f060f485712256472452b81a48743092c10b439f947a2c2c5ec8a088707095410b437f8042139a1bdc37b17e90df61ad884517590dee55989e6850f0a1c32a4259a4fa219210cd0f3093d085e12c837b00fa161c10b899b15b60df431c813b0bba11b430886230c3a247c3578ced158e077c1bf849f15ae43cc904827504ca09dc1318ac306ba23dc4838ad515a615b435f821901d10dfe01a837d00fa18e42ee873324b61c2c6414217842e0df6676877c842f00d403e85dd08d2161c31c8733051a0df419682170e16223a1bec5dd0c3a161c453425984b24ee41bd83710ef90dee03e800107510d56342868b06f60cb212cc07d0c7a19042c388bc836f191c49f832b06a9039e1048b9880fb33b403e408f873e023a03ec07d14b206dc00b80e70a4224620b2c63724d9039e0b2807d836e005c073807d054e09644f6925b130a147c4f34259802e261401a80170c8e24fc63489f108961ccc28e89e70d0e1a3c3ef80af04b2149a0dbc1b7116214aa0dbc52b00fa06dc1548a7316ca302c91987c50fce0df45fe837f0b861484539437f8e6a4fac74f912308da2fb45bd83bd18224ce409184e9268e47721bec1b700fa0aa428c8a7286a714745de41b782ca170c2908a5882cb296492d81558a3e2ef2076c03512e501f658a80e700fa14ac51385210b861cd4513851f224615c459140e782aa1d1a03ec0ad0896039c03e830d1a49039e00b89ad08da11ec09d8637164101f600b89ad03be02b41ba838500fa24649da8c69144e2c842aa80710b020324391820d1612039c0a5927706c21f043e280ed0ed206dc28f80a502c60594591812d110101f61a982a700f90d4e00b852113090c2e06992fc8603114c1e341f1806a07c448e42d7847236f2169cde9169e2c1a146c22500023702102c03503124ad456f82910236160a0e8c669207e108c82541cd916e104c1e082dd1f5210ec7df41c5806a0c0209fd0a7097e2d82089ced9039a044c1ef8ed48227071476981130d01001e3c48783000d044e0e88ed3027e044c6d9878707ce3b5a089c11303a349a444c41cd87ee36ca0e2c3eb1db104fe76c813f1b664e0c1f58ed2827f0fdc76c411387da3b4a04bc09722b90256131834f038a0a32048c85d0951007608986390c6e17542d58017032e21742c8801d012a0ca4048805d043d024638780910615025604a805d049e488419640958c7218dc00b813f0123070c04a92bc803b00d434785af039a0b4c00e8cf9012107361458329064e066c59c8abd054104fe01a889a82271c3c6924097874202343a14035827e044c1be8383012e00d40e6871724da4b3c0e88681136107465168352837f0804127413f86a600d416b82012706093a089c113252200d2089c03503a206fc2ec92e4812f0b5c04b822d19dd025e01a85d919de0f7c1fb83f119c230ec6748b4f270642346728cf10ce6317201ac409006a0dfc1c18113012e04fc63984271ada4ad413d4097812e333409f8c7307060dfc95a8d6d09922bdc626413f814a22aa04bc09704ae))) (q (q (ReplayFast.packedGroup 6 0x204457f8a4d06c22cd40b8861f0e56454c1b586bd013647bc86a8c6b166219e4997897707421524435863521e21b121fac22b135e28a40ec8391218a1c8c598915316690dbe02f8282852f188430d83e685130c34328422b816a08aa123c2af048d02d606880b500024bf20bbc02b098605da088c31d16b902d611580d1016a02b4088820f03ca0ea405f88af194a01ec0ea88b103d603442988607002e11848f4931d269e1d2c06c890b05120aec51c4289863a0c5c5a141cf908e01f2088c22b01a24824888849f0456034414b80bf0752079405688af05120c34125873d02223e9c03c807b10fe22c40ea874b0c0e24d4904864119c61c3c1b782630dca08942b3866d23d24da41fa885f20ca073c16f877711d21e0c2f08e5b1f6610fc7d243f587ea2d72144c0d11f4e0a2414b436f80f201ec4ed422b95fe02d400b822b166219a45998a2903b60c7498a8b230f7e208c39a9153166a195c9a38b2e845719a405a8385002e196451481db16662bfc18e93150f8a204459188d106de08ac540466986b2230232cc659016a22c457f83611669196605a8a2903b6005c59991590f8a204432c8b31164623441b78b35045708ac5974659816a28a40ed8017166645643e188271646121432c93530c5a2cac24c93171f0e3d6a32cc0171666184c4588b348cab1484514463d8a422cc2305c519165902d616180b48c0f02740218047020902d60568b1714ba02d42908bce816b4fac52e8519179a1a6c24c873503da034405f934725fa1a5400088db00f602d41328aba806f26e401b45fd85f2168a01ac0350dd915d601a85748bf300d48bf409d806a0272175c03505d5018601a80608b8700d43e745af806a20aa055c0350155037e01a80de834700d40d14589806a2ba22c1c03512610bfe01a82fe8aab00d4305454f806a22e22a2c035125114c601a89508a5700d44d24527806a26f2273c0350ed90ffe01a83fe870300d41c042c1806a0b0226ec03511a5136e01a84da89b300d446e44c9806a196216ac03505a9061e01a8186898f00d43034121806a048220dc0350835120601a88f888eb00d43a640b5806a02d220cc0351675104e01a8938881300d448943e7806a22521e3c03512010e8601a88f2873f00d4341400d806a00321cec0350f2d0e3601a875c870700d43a2437f806a1cea1bec0350e350dee01a871486d300d43854357806a1c0a1a9c0350e210ce601a8696866300d42fc430f806a1622181c0350a9d0bde01a8792823700d408d42f5806a149a0eac03503a90bce1fb906c85cf489425e937e85770b6c1718ebf1d6e0f5475c421785b60b8c75f41b79d5e3ad41f18dac832707648cb4153902e4552093d33d098d047665e85f081ef1c1c2a240eb907211ba073c0f7000101f60758153042e01f4093811d01ce2764068847525f9039e0758153023a2d540738b8b00fa06dc1148b9f057a0aec33585dd178a29641868127178e064c97782f3177e0804904829d05322eec0e5825724221ee43f38419077a4ce20c9c0eb02a62d540738b8b00fa06dc1148b9f057a0aec5e386b30cd617745e282850f5a1ea43f387b50d8e064c19c41b7823a0aec17388210bfe06da173c03501d6054c52c82bb00fa4b1c2908bc324b624e2093c15301d60aec03e8709269a2e7c31c8127061a18f432087010b0e039c5c58a5916aa19ac4518bbd0a3a04d45e187b7268e2f0215dc15300fa085c9dd80eb22a62f0c093830f0d1a0d4c506424b80220dfa114c36702eb098c13e40eb806a054c10b807d0b0e039c08e830d01d605d411480d103ca4bf48b780bf061e329403c807b10a6092429e915324b619ac04e88cd16763e9c9a787130ace1d2c315838d03b6291c51b8a7514a229b44e68818845305d408e830d01d6054c03e8a0d12b2076c919893722a62114114835b06fa0acc4e94229a62a1f246034175823a0c34075821702a601f400b93bb045219ac3e4817503b620cc1818c0882eb26141ce8a74823b085c03e824b024d03ae01a87bd0f66054c10b807d0b0e04740758175002e18e439985dd08964eec11489850a4e184453a866b03be0bda0bac153042e01f40938a0d01a24bf405f830f146e329429e827f22a614c4528825714ea0af490840eb806a04743df88230f821eac3d28153042e01f42c382f506621c8c15d8357024e03ac06881e525fa02fc0ba830f00f201ec26c866b119a15242b389cd0da903ae0a9837b12b20d8409a80eb05cd0d5e01a82bb023a0bd403e92c71272177215dc0350662047417a87bf1046054c10b807d0b0e496c15d86390e664b1c2ee844b0452149c308866b093e1abc36b90f324121524132827504ee0844199c0e903490aee92d821700fa049c1878521180e0acc4f640eb80fa0aec15e80eb06ce0252198c11d05ea0c0c2908c08861f034497e8bb706d10c0e92d851f17ed0bd63de87b302a601f48a988450c3e1cac80c868d05ea2eac5b18c7718010bd617a851d17e10bd63de87b30a3a319c5d3921516b904760738a47023a2e6c8a98b970d1a14745c9411d806a1b2c0738153042e01f42c381db05ea272c08e86390e66177422582290a4e184433582f78d5e022217ac7bd0f66054c10b807d002e034497e80bf024e329429e82490cd62e24290827f1f4e21c45cb82570e124cfc8ba8b948513) (ReplayFast.packedGroup 6 0x195c04683ad0af6136c64780d712761a6c91f804303dd136e0538453045a021c1808c110cad132e08386f9035a0fac3d3423391861bfc11944098a0a268c2834087845a029c2ea86010822021c2768409002e020426588bb034606ec2298597093d132e04685e90afe15ec887860517f5102630089a0810f029c30084110baa021c33b84cb191e0b9c29d800b08121f7c30f9336810f029c30080870823175437086610c51021e04680a7045a021c22a841107aa18042ea84db0dd21b64005840889b7029c30085d509b5021e30085d5010e136e20986288823180405385d5092e126498e80810e5e1b64205c1a705e908b605384f31a66102c2298411092e08b420686e70c024c72116c5e9011a10fc053866909aa354c1168d84882313cc04683d5014e102c2298d331821102e2798d33082230442054411882212de24f80a68823029c006c5391aae16442c7800d078d1036320808c881702342c0857f181a0ebc5f343d58afe15ec5fd83af182d0c0604685e9087e10f46c842e789da19dc46a422d87aa0232053c305011b02342ec83b309de21843f7868d014e0b9c186822d060217a437b857d035a15fc2bd8c2517f630ac5bc925f176a11a41af8a8b17aa1af49cc42e78bb20ecc3ec801509de21848848d250d36069c257857d0afe15ec6128add081a14fa053c08d014e02342ec83b30d1a13bc94188610fde1aac26e822d05ce0c065bf93ec85cf15fc2bd8bfb185630a43098d9507ee314a116c5d9076613bc92c40a78bb20ecc34687d9002a13bc4309109014e49642da822d110e10344368adc845b1bdc2be857f0af630bc6008c2d184a2a445be86130d3628ac356873717b5029e2ec83b30d1a1f6400a84ef10c21bdc2be857b034e1ab439a8737186e30bc6008c2d17b62a445be8613145502366a2808d0bd2029c1168d4b07ee31042688d3f066e0f7c69482e70abe34ba173c60108a61ae4180849f0822179c46182338dfa0b9a116c6110a45029e0468d3f066e17a41fb83df188234a40538039045a352c1198d2f08561b1a119c67b0cfa426a116c33708b2110432a84531b061ae48a18cb10b6e08b48d5877f100a182c68a86910dba0e82053c3df1a520fdc620808d066e17a42c08d0b08162004401881b0e82029c6a585c918be34bc6c186b91962176c119863d0be1029e19b845900b634fc2ea80a70dd21b8436c84db0016264c2c482f50156114c27f85f31a5e342469c40a7866e12dc33080a688170cdc1fb8c4107be34a4291840b0cc212da291c5e9011a186c69f440b87ee31041ef8d29011a102c2f444b788921ab2205cd3f066e15f42bd80a70d961b844c984530daa1582053c5d5253e4b2469792a51f6a10ac462408d8bd216042be86fb1a96175437386971a5e0234053852f209a017c2f98d0b08161f5c3fa86910afe15ec26884f30a46058464440a79a8a181c37d8d4b0bd20cdc1c185d50e0617fc66e807d1a8a198432f83df1a520afc1128c9319aa34e426884f30b36322405384b70fe2169a381c3371a8a005c040866107060f7c694839d111d1bee2f486550d2f1a5c19b86fb084b114c02d84248cab34bc32a858118be206c40e87db0f021d6437c81ad036a1bc42e891ab10de00a484f46fb9a521bce1ef8d448ddb2fc428f8a6e8daf159c0b981e9033d1b562158d2e8d8f101484792a08d7b110404446bb888201f230dcd4b0882186a305c57d0af61b3c2b045e98c16315c2f487ef18c9182e30586bb09a215fc2bd84eb0bb231bc25b87ed0fe64a0c619815f0a451aee945860a8d2f3104341c3f71a8919ae1f68c4e8807100c3e988308cd316042bf8bef17ca114c60846598afa15fc2bd8bfb097a300232bc57f0af62fea32ac42d087e34ba2afc08d0b0215f421593cb0abd19061f58d948c7b193466e46218b0215f42bf8be717d212f45f2461b80fa33722afc57d0af610ac2af460b8bd23192303c3f71881181621e83eb1b190c161f583048bd30fac63a4531881215d429b86bf0a6614c22f0c3eb1add166e00b80810b0215fc2bd859b0bc227ec50189f7097a10242ba85370d7e14c62f585308bc3005c9da856313e5166e00b85810afa15ec50393b513e90bc699a882485470bc456682a31635109624f8d570b1e0f1a201c4250805160e11c81fa8a6331542c141558af62f0c2bf8bbf0afa2f0452c87351186055225ac225000212d214ac5e9052914b62a084571025130e23081c489574af413f43f58e7219921c4cedb07be3b8a1b5c07d26a107be5ce81ef07c20f7c70c41ef8c0a40420b8c00d079102d644e87b1050a02d2096c12d045602b46768efd18d204b41158ced1dfa1ccc58b8a29166a19545988aff24660d843df882303d24ea49a3854911062cba096ca29025a05c458b831d15fd05c639b812d061a4332096c36b02e22c5c096822b0b36111423484a2825b2cac5918171162e28a40f791db1666454c59a860b0c2605c458b84010a921aec59786b107121eec09643898e3e1bea096c69b045626bc2438a2900e205c458b81d90ed61d7c0c981b1036614b40b184ab025a0db46454171845626bc51481d902e20e243e287bf0ebe208c1b5873500e2130c85e8b2b164607a48a9934723b60fd459a44c3845626bc2438b2287eb2cbc32b8b3286d718f45144171845626bc1ac83f50f8a)) (q (ReplayFast.packedGroup 6 0x10fc779413786023b0c22f82d71c6a3b347558ecf04760c14761843d026d0c1675582d71c6a3b3419b82d71c6a3aac7678ecd00fa10ac1828ec6866f1aec7684305860a36c419b8ec9169e0f8c76242d7a4d23b0c76683371d920b5c1828db11d5601f42118ec70c320f5c76242d79d9a49a47618ed108760b5a19bc3e51d860cdc2eb8354866f0cdc71a83e51d863b4416b843520aa3b321aac3371c6a0f948468ec2866f0fcc6d883051d563b4421c807c860b4e0c761830187d63b3a125c24b237d0b5e03e8eaa85ab003c8404297852e2da2164c42100f90a8e11d82d6852b0a8c439899e82ef1b948aa4065a26e01940bb425381c61d42106c6430b724e2412941218e6a127a06fc55b15d5018602b812080bb304433b9146803b037c00b849f003a018492c401d811a00742ee80df093e083414a824f00ba4bb214ac08d24d9037e0468164803b023439986651aaa0304399808d24c216ec3328633002e020445183b508d202e431b85dd075602140f4910f124612ac0c2819b003a4bfc06f82c90fbd017602e925884e31ccc2e0423384660fb41f58e2e846740b41fb8e1a845b1c1c34d8588843f38dc16f8e58843b0154235420587ee24920fac28304fe0d9c0cc92b5039d0746060804c839b30dc27e412180aa04820e3c1d11525070e03e8bfe836b05d441241ad83ea106407d810310d20b520c8c49b043d03c600b80810fbd02b614280ad102d02be14a84c880b3093412a80591561021e04387748137026c0da86db0dc603c45d881ad116202041b88191038616ac2da85b7015e23ec41241c381e22ec41b9827d098e25da0c8c1c3049e06d40788bb111620dcc8558283018206140c88081061e21e401541c3836a03c45d88373050606440c2827d0db61d4c02e81c304ce23ea0e1c21f11660e020dac0f1176207341b9827d035a071c1b8868b098e06d40e141cd81e22ec410e8373128625040d680f1116202048a988450532482414e88d911be12741028d5d00fa129482e911903a207342a5901e843b0dcc07881ad1762071c0e1827c838f02e445281ce83871cac2638c6b04e106d645f8354835b187c4589153035a1cb41d541ad9162454c25480f112a5068e87986948327170c90d4155843a120c24389fa811b02342e58107838e04ea053c7330d520dfc2ea801701021a143ef83e6811b172c00b80a70cbe0e8436c84130baa1ccc354837f070602042e3808d020e21540aa832d017203042b784e7128e1d941e2845b0056136482b4155820e0a3405385d50e661aa41bf82790706005c04085c7011a43ec24f863f0b51041e0468001002e029c2ea87330d520dfc1c180810b8e035e2f581ee814f005c040825e811b197c1c18017010208342e582770c3a223c22588a7011a092406785ec811b093c5af81ee810f023404380d7189d02361f5808c810f02341828087019a023405383eb1ab5035e1f6808d814e021c04692691a510236043808d066e035c0668c4081af023434140a787a61bcc046c5d9211a021e04383d30119021e0c980a7010e02341f5866b084a356a043c5e9011a06b421f80d7014e021c24b8499020d021e0d18087011a0eb42c08be50c4213da083c5e9011a06b421f80d70346064c053857d0946115422981550812041c5f887350d36256c1be41558bd202340d6843f01ae021c36b8bf8820f10040aa807d020e15f40da86f118b208cc5378b9513d60c5c3ad41ad881a035c05381930c02104488741a3810e06b40464193810e02340c981a3035b138c26f8c98834717a40c984db0346101440d87cb10ae02320c9c0d7032615942b18549010e02342f481a3084e01f41f581ad09c632020d6c5e9011a109c03e80d7014e00ec37c86f70b02100c5f28bf708ce125c5fa41a38bc202320c9c5e9011a08b406b80a7011a041c37c85810afa06b40da86f100fa2fa424b8499180627ac1f583ed0ec1035e25b8087020e15f40d681b50de215ec06b81a516fe0d640d18301180201f40b985f9033e29c44f681e702aa0e3c3e2875f0325068e2bd80a7010e035c0d286e9096e068c323896f0c6e0e0c330808d075a1874447836719061a6417a86c909ee196429d84da8347167425489611269035e06b86e70c22152425b808d020e1be437b857d0de215ec0e18577185e13a4368883f104e068c61683eb0ca5068e2bd857d0afe30944b485d5014e0e0c30e888f0786068a0e1c0d7014e15ac31d86e70825035e25b857b038615ac28680a7011a035c2f441c3814e02342f4857d0af6300406bc427087e35d422983d31abd021e05380d7093e070c06b808709da136c2f4808d084e10fc6ba86e71922132c1ea81990016175464985470786183a276c0d70af614340e1c4cb01ae021c2bf857b09e613b426d853f0a821c1c0e1922517f5132e06b80870afa15ec26584f309b63002265c57d0af6035c60d808d075e300206bc087014e02342be80d709e613b420084db09de125c0aa807d09fe29bc5fc8c032126132c18b8b9489ff202c29f44ef810e035c27984db0b0215fc277823317cd13be04380d709e6136c2c0857d17d1136e04685e9084e10f46b440d7810e02342f480d7045b109c2f040d781ae159c043880b267d035e2be86ec810f021c1169258810f08b404383010b0215ec5f580a708a6115411680870602) (ReplayFast.packedGroup 6 0x17e405f8593033e05b45818145071a32ac0508904804701f46768a5900da29c48a887bd0f661f143af80c504ae026c53a811b14e6261424a8023029e06c4513833d188e2942098c08f00fa33b452c806d14e2026c53a832322a21efc411815b023629cc38f936d0dea1b4a062c0c5023601b4530807d093e0fc2062c09b14ea03140368a71111604c41038549083a15640b98a6b0bf224d40a285c51076103c4aa4207811e33b452c806d14e2026c53a807d06324532098c09b14ea33b452c831900da046c4c2809b14ea29cc6768a5914e201f48a8814f051d03166768a5900da046c539809b14ea1c7c05280c5017e261424a8131040e32cc1474207814a031404d8a75023629cc05f8131130a01b453886cf09720a3a098c98519da01b4538809b14ea046c539807d14d20fb48ef86cf0fc903160368ced02b6296408d8a7300fa03145348a610c5a0c8c9b640c5814a01b4538811b14e643cc5138573017e2612047c06d14e2046c2478a7280db046c539809b14ea1c7c446807d24b629ac9108a59018a261424982070662289c3178a3706c24e8c659834b0f821f143de822d0f4a1d7c3c8830d0ffa43e4035832900da1e340478a4702621692198c2070236031403e8a73130a124c1f884a32442296404d8a75097647d48798a4714a2095c1ae85fb0f7a1ecc90882bd146d081e08d80c500fa29cc4c2849307e2128c9108a5903be026c53a871f14320f9c2f78535144e482410082070279031692d807d018a126498b919512a505369a883951369031603e925b013603148f48cdb19c64d6a062c09b14ea496c535922114b229a40628a3706c202fc03e811b14e611e41f881ed111605342fb834d0dae15244e6838b061a10920a6d39b0096329c0a6819912d5031608d8a73013629d450c831901890b366a88330818b01f4166882d0f8e12d4969406b80d6031492b4323813629d418cc361146d0a3e8798a26845b124c3de87910f8a1d7c317828f23e61ff20dfc4a907e1046e08d81e7037e46dc08d41bf86da046e0df8a7114b2005c4c2888b00fa124411690c509621f1461388c50a921f9c34d868f0d1a046c20e84bd246e24142bc83bd07f22a24534422d837e29c41868693184d06fe00b8985045a125c534846d063229641e483c3146e00dc191838f0bba019c53a8a2706c218c40df8892879326141f383228787005c4c2822d092e29a4236831914b20c8c033836a871f222c6344323819201f4012915314e908b6116866686330c3443a411b82361072116c4cb0e6601f41e840ef8c5e076c18c87a70f8a0f7c07741498e26056c03e8a7314e229d44c28a59144e0d840a7838e81a711b407593d915d900de03e85d701a642341d983b70fb2004c00a8735045a3554356808b08be218434383230b7e1a640a493d1006d08b6069832301a6175c1d987350fb2005400784cb270601f426e84970c3a08640d3886109560f244da40d389964e0c2eb908d0fb2003c43080d30dfe1c0437086612592167c25483a707860f32069c8610996175c3ec800f093e0ecc9c1822d01a612a410c850b18221712116d38300fa26d426585d707661f640078861045a12a410c845f013611b43088b4f149e0a3448284d2845b127c069c01701a61a3420d822d0b79134e4cd8ad715b6037c56a81e110cd132e03e83f127061c92006c453001a127a264c4e3026d05362698f8909aa3daa0a4cb0b029a052225bc5691bbd129e253905d07e112ae28290930a160cb2025c04b008600fc9a844a1932e2b041598ac4807f128401f84ab0cbe051414b44ab808e00fc025821903e91286021804b12bd126e30682c88907307c1598bce88cf2f541598c2887470acc5e6403f8086012c02380150022003c07483a3007e0ea40fa805f04aa02d428f80b6874722a4328403f802a004400780e918f2012c02384670906066401f83a28907010c025804706de0952233c0430096011c12a824f08ce0dba01fc04b00be00fa233c1990086012c023825500be073c232cd8303dd00fe0218254807300fc01c8e7e88b716ac2db869923c105ee82993830079024e31c86350c6e05ec0494455a1f6119425443a3874601f2212d1092516127c0f78fb50e6a0d5a211c54924b1046e35f8c38820b046c32d873d0209108616f8dac883f01d44c843ff8cda18341ff441980fa3d7a206c07d07e110266aa8854843b016c10e43f187e2000447643f19f0a232c1f891e90b310fc61128f850b320fc475984d109d63e0408a84091bca057c20682550b9a30d49448f47155e19e417c8c5b0b46104600d83a111fe4bb2206c24f08134a442cc416182c2235a1f8c7ef12a50f967ef83e507e23f4a202ce8716b1100e2018a8505522972201c22b15710fce0c0818b03a90fb652c8a73130a344c53443e7883e31b450c43d5951e145454b43c39a4614221dac5431ca50e6e0c8828c82a30be40a840df87362b5406f8aee8757000c827437d89420dce9eb8af30aba2b8a1b8c5df066d04e63ab8767088204e21aac04105050cde11d85cd0239086610c801701021ccc89d88a7066e228c92d86390e660da409d913b08d2127c90490f30d6a084c1964219866e496c31c813b0e6644ec3018218866f1ccc89d8639052f005c0408297082604ea182ca410c26290a180ca23248a288216bce3d1dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x12da065c863052a2c3a058c12b0cc20054048861d0c4a1e8c04080cb081602c41b380ef86d21b22058c015010204ac3d180910c3a1984058849e81d70054095809101d5032e09580150122032c075c56b052d032e09580150cc23144046827b0f46020430e832d0d42021424f80910c4a15342bb8555019609a407581d1033a201c09f846a81d7012c0c681431192259a065c0150c3a04ac3128091038902c629885a8812f03ac00a8aed08da20d200ac0970f46005c02f87d9002a05148b440a79a464fb204bc0170b62017a035c0b1002e08da012c023004a03e428c8110804b03e48a98bf703d2032c4f380710e6a04345de81df014e2fd4249872700fa0c34012839106a203540358b5d073206c40d987c10f8a1da43dd93a9268e058c2a48bf1026604bc04b80868197029c5fa810d177a03e403e822b0046032c18680bf262e2f9423c80ee8197029c5fa80cb08f22f942369198819708ac07c807d07e212645f2814d0196048a0a6c10d0732454c07c412381f201f41f8849917ca04345de802303b6029c5fa91590f8a1f9c64e81119f6a2fba053c01713ce029c0aa847b276a2f92053c10d177a008c088801713ce04345de802300fa01c449980f9276a2f940648519004a2fbc5fb8fb5014e2da2086c10d02464a4c5f941238a42008a086c0f915a601f4000802319da2ef409189e7002e04341158bf517ca18bc2f784790a51048e03e8ced177a048c5fa93b50299048e190853502460d44096820124122f9204cc099014211aa095c1910cce188c30e866f0256247c6b8412b851a21d433386230c3a19bc3238733106a0e741ab817f025506460e086670c461874337891f0321070604686668323064400086670c4607040e38037015e21342d88666838f012c02641918cce188c1468d710cde1ccc0c8800f03831f641d241a18dfa0704624837a833f093c0e88b60831306245888df683130f5c1f78fb082ff11a40b6c16d24b6361a0b6cae50a3e28820a2c1e5017e05b40008cfd25fa067c0a2884282e726a458982a713a9046e05f87ff12d903c61f881c700f900ee0c4811b02e63e347b681d503423d240b98f6d02363e3401d84df1ebe0b741fe403b82e6062401d838312a500ee0b98f6d03120a3c729803b02363e3426f86a90d560dfc10c86e903423d242ea80f107420d9c364852502fe242417383b10f9a3e2a0eac43d085e394c00e83f0834319e408d81731762320c3d081b926a106260b9805e823705cc02f811b07e2077442d813a823705cc373805f1eda0a3c729811b0d561aa410c865f0826324c17a84d109e605fc92d8c8b0b8905fe7b6883d0ad21ebc146834314a905ce2d88f8d0b96394c01b843708564e0c1f882d31ef9046e05283ad087a10cc21f83f11f22017c2ea8bb1002e18741c1865f010247347c685c7001a0e8442a8d930a6e004400c80210142071462d8367023505060a0849109262a520a0c98f091e2632004c0091d41037e0268ba8815f026c057842306e503460738396815f1524068840101a2152406f817303ce3734057836d0899034692d814101a21e2a0a0d25b0282156c42580d102fe156c4cf818904320a520c4cacd0e464e8c3e2875f031208645534189959a1ff40388a1e82ff2b344cf81df091621dc57882b310964db437a823e8283496c48d40e783ce05cc226800b03410346073891b01ce037c1be85490ab605040b980d08283005c11b8af110ee22d40b981e5017e2b84203816d06822b34166814107522a9a073c549129d03461ac8592808f12fc0154027a66608b2005c0bf001600740cb92590951002e0ca800b032e05fc0c480471862009c8e480af017e039c1968247050203440ea40e7832a06240cb80272392002c0bf80e7061e296a073c0e7004d091e399808d0cc61a1c34780f081cf265412740d181721d92013c027015f06543fd4027831205fc06880470136336c35486ab013a4b0c1968027015e1fdc14886751906091a068c189008e02744ae81470136336c06887730fde257a068c195001605fc0c480e701a20e02147c08d003a199a140c08105de232441284a6848f09f40ca827e845b2d6c1ae8b52840f180c24d40f78dfa03da0a9c58702a5048e1908246811f048c04740338066160a0d4c7270e1905a6161887a82cf10b4140415b92960bd20a0c2a90281053e59384168293255c4af413183e6153a08dc00b0c2903ce0f98544818b2a341598a5e81631e2c2d9408f8a02249c9d7408791ce4db2034c55b261500be3908e8e8047026c53a8ced14b20c640118ced14b201b4538807d011e4532011c0c504ae33b452c837500da29c408d8a73013629d438f807d0a9210742ac8a6b00461114316847d0cda459448286ef0d5e12f45288a6d06ba45443e287bd0fce1ecc043833d09f606c42274023813629d40368a71083a031412b8ced02b6296408d888d00fa29a409886cf0d9a45443e287bd0ebe1ecc0118a37029e261424a8149188e294419e9211036205a40b382bd01e6291c01784bb016228640348754829f008c052809b14ea046c53981310d9a1b3c534806d14e21564535841d02e61524062825719da2964445807d03ca17e42c9816d16060d9c1c68a5104ca06a45134023813629d409886cd0d9e29a40368a710ab229ac20e81730a920314445802303ca) (ReplayFast.packedGroup 6 0x408412783e31e76403a015c0bf2042005c1f88e7f190a4b643ea8353074a3cec631802b023632e4811404f817e303a023ca2306c2284a015c01118c5007e00080fb0206007c04d8cdb019607cc03c801700560ca41058d5501161cf405085af02b20f341d3402b81f6040c0928001003e026c66d80b1252201e407f8047009e4d6c0158c610675013e07f8899000201ec07d8103003e027404d8cdb01624a4403e83af053e013c35c884710be061c26b82df011e3a045c68167202d013e05880ff25220ebc14f800100f603ec081801f013a013c00f851b0a3e144451f869b0fd20172027c2df0711011e07f80fb0206026c00f84610002336c92580b1252201e400b822b002a0094142822318c61aa4355802b08060aa4290851916ce2f3424c859718c21914266402ba6b61ae418d401fa4b61a1c34780cb03e6007c6aa802b2252228c0f9800100f201ec00b83a704da011c952402b8056007c065800101b6013c0488c63000216d405880ff0206085417592f6809f032c0f9800124964a4403c80fb020642c406b812503920bac08282bb009d036e00f8d55019607cc0008017097e1cf405080db0bd60e9a015c01f09a2032c058929101fe037c7328719254e00aa06fd291000208940e1401f81964a4400080ff0206005c0f580f30652131c00f836f06ce149c06dc63f093d035e19482150811032e60280b1802e026c2ea86e50022000403c80b10196054c964822318c5032e04d80170a5d02c600b809b0baa4a7c000801121521b9403d80ff0d3a1de41838679035902ae0b98b0d149205cc5d140a985c60b6c76040a380220a0a04cc3050045018e1f9806301d1025e34280ad060502366da82df1bd9022642c91468107147c011405f840e09fa01dc09b19da2f3c4fd848300762ecc61080a9002a009435981df0c2608fa01dc01519da2f3c4fd8483007604b45b980c709261c9c541831d0eb500ee4fd8ced090600b68fa84a68057117c4854015950a2dd400a8bd10136308c91987bf1046148460f81e9002a2f4404d8c2306c21cd49d493470a92220c60e40158fa2488460f40138e1211743c283c68023004400a861d0136005c04080130056032c016866f0276025c31a8a79016100b600b856f082500ae00880150f46026c00b873301960f1c33a866f0ade1a42008c015002e004400580cb00be18dc040827b0056026407482968057005400980170022012c065807f049e035c04085eb0706223a008c05f002a005c040801301ae022422980110b9609dc06080b9019a43cc041802b049e293c2f590a7098a223a008c05f034a117c00a8469002e004c9da858b01ae18dc051866100be02243d180810c3a032c055802d00221abc0d2854908da026c323830d0c2207441249209255a03dc2ed863f0076023439440a3802a035c330863700be02243d180170102187406580ab0d5e06942a4846d00264ed4234809b0c8e0c3430887d903ee075c03f832904320a5c95584750c7e1ca49a8808d81be03d438e812680bf09e402f4089802a18dc044819d08d60a5c2b6854c8113023400a408381b6006c31b821d033e11aa02fc0d701360054209801501ae198431b80170112426c9c180130492032c3d1861d04ea020c9da808108960bd4051852b0d7e15d42b5867b0bb626cc02f807c8147005431b83670c3a026c0e24089802a18dc065827521e6035c3308013049e0bfc1b387a30c3a026c00b808101121f6405187f7098243f2044c0150c6e032c13a90f301ae1984009824f05fe020c1ac8469276a026c186861103a2117c5bf8a1b002e162c35787290112037e1ea85210ec5028e17f88c90056028c20780ee810743cc1b386370136005c040804b243606640c0818b049e0bfc06f814301d223240518083081e43f408540df92ba329c04e852d21fa1fda06bc8350029032e065800f0f461f640f7800f0f461f64065895f0136005400b8081082615bc1e2847481970b54009824900b602c600a80170102112c0d783830749025e963873306522ac202fc05f08e500ee00980150c8e089401d890902390246109920880bf0054046864702f60cda00ac05f25161aac26e401380261cd400a84dd099e00560958013092e00542b791530825004e00a80910026017c04091690d124b2423a4091802600542548091002614f2048c09700262db400a83f100fa1cc402f80af0b6241247908e951c5203942e682530a42267a009c12b0cc20054048861d0f46020405885cb0fb2004c234832d11c60684065821905da16a2065c0150f4602c409580910cc2020430e8469065a238c357858b07660214312830d0c220a3417e8a1b214e086439480cb0fc602144da83d50a420a52065c2a1136902c600a8085016233b419680d7019603ac04680150256127c14682f90122187431280810aee086427484f3038a35c406f8367029e11aa06bc015025633b4058828d065a02443d186610c3a07c438380810a92035c04682f90cc2187431282970706228c0e2815704360d9c1a782690665035e00a812b01221e8c330861d01620a340f880850102035c35f40cb95b22842058c469002a189409580f901620214330849f012218743d1809701020c34196858b11c61abc065884b161e086429086ea8197184406590f304ea251207cc08506fa02bc268807d07ce)) (q (ReplayFast.packedGroup 6 0x269a097c0891df904b6044932682570224967412781122cda092c089139d048e02c82f6823b02244c3411b8112263a08ac0891381044604489ba821b02244e3410b8112270a084c08912f9041e0448998820b02244e841038112275a07fc089130103f6044899081f7022450140f98112267207bc08913fd03d604489f881e7022450240ef81122782076c089138903ae044899e81d302244bd40e5811226fa071c08913190386044898881bf02244bf40db81122722067c089130502a604489dc810b022425240838112278a040c089131500d635282df00690166044808080ab2c6458e4045802e080a021c0a911e9010692d8055008a01040218089010a426c02c84591aaa0924067935b2526035c04184a2819f355400887090e1e08bc31992f680b3016403fc01707e9016602a80450082010c0078089010a4a4c39a87732136015c0f493a900b201fc03e80cf049a4824008845110bd033e0f588851f6a2f22041d20908a101fe044808521361dcc39a8055001e015c0f493a900b20114020807f0b9e1ab4008831b0106009203fc055008a4d6a02cc4571b26056c35b83a107fe41fc02c40578112128a02ac089019e004403f92590b220c3c02b8055030e061414140d787120f4c1f58ee8819f022423f807e8197005c93640bf81121a0201bc00d019e380c01b8e110022175c8b48dfb047a0edc26885cd0226058427581151c1500de00685c9019e380c0658d9f017e377432687d50ef6207c0ff80371c0d033e1d69300819749a498040bf82de382205bc64702fd02c600b92bb073500d60c48fab1f4a0f8c6f6403195da06fa00fc01f095100360068fc70022402c01a80b7001a3f1c008900b00624a4470780b1017d00de5a78a7e806b00d405f80372522383c058cb4f15e900de0678e76806b00347e38011201600c60018418801b106400680311fe202fc21f80351ced00360188ff1017e10640588e77006e109c7fe800d11d500de06581a4806300dc80580cb02264a44707815d00620c3411e82e30bb2117c9ae908d200e1dfc73b84e1027100de01b845f200d032e06582830fde033a065c0cb27924c0205bc0b71fe1033e7f88035017d032e186800101120a6c12640bf817e4a442389002817f05bc80140b7887e106201bc0370b9639da01bd291002e004411e8037015e10ac1288ffd0b3e1a248b44035875a3d7c03e80b1087600d480340b1a016005c008801f04ee128c22a8f5f21e60bc201ac0352601029e24f809c8143005c13840799d2e0fac03c409d802e199a03cce971cfe0fdc1ef8da51d1201e4340409185e638741ef8e2a802f005c040801104bd023e27c8ef0811301e400f801727d6189a03dc26314964d3203cc01f00f6001c94880bf00f101ee03d8089017e0eb400f80910022023a048c01f075a0e94631801f23323cea047c3eb187d022600f840c80f7007c1d6895e80f3007c084405f97a61474533405d8c26008a00fc05d093e007c185405d803e017402f825480bb017402f82c30932007c03c81ef06120c4203cc7350d85017602f805d0586005c044816d00f601e405b82a90a323ed45524089803e017c24c808f07ee0f840448fd8811f38041ef8dff01133cec6e2407b942e14647da8aca80f3017c00f865c80bf007c05f81ed093201e44a7845f00be07ba03cc01f00ba02fc0f68499002e1cd435493a900f20bd403d84e926b2304203dd2f109020a2c04480ec80f3005c39a81ed27521aa436d80a709d214cc56780ec80bf33f40b8405d817e07b400f91fe809f184c0434039802200ca015c04b113d001e0839021074a0fc40038285005639fc027864f00223f342dc80d9048609d47f585d300720e1c0fc877b0f3a0ad40718e17057e0a14121838703f21dec3ce82b504ea00441708387048607f47da84630a4229ea027c02b000e408402e83f100220b2402782251cfe0a143ea877b0f3a0ae40718e170492092a02ec007074a40840158e7f01b2013c14283f11f9a294c15b8385147900ae1d2802b019e257a027c3a507e20afc0b682451c2d001e01583f100ba001c7f5804f00be3f32027c0071fd601741f8802b009e31f476f404f809e001c019c00b0505001e02e804f074a00ac1f88007059209fc2f192b5023e0d147d4932705b60e847e64007809e408c01983a500f62a741398f392042172411283f11e32001c3bb906500f101ee02e83f100563f3499382e300f3065476f405d80660e94192805d0492194202ec3a500660c941c283f1009e193c811822520423c6402e8f3900f2258c13982c880f30e9402d802b06aa01fa02ed2d7000e1e62027c01100660e9412692ab214e013c0088033049a01740088fcd00560fc47f5805f85c24c9a02ec0111f9a0e9401583f1264e0b8c76f86e90fd6293a027c46306c648aa019d021074a0fc415f89fc80570e9402e8d55005606ec02e80790066013c12692ab04123cec07e83f104c201ec13f805f023e4aca03dc04f00ba093479d82610bd642a400b879480f30174015803301fa00e41f8804f044a40842d3877b0f3a005c0708285041a2e040bb902280bb00ac01980fd00720fc4810801103d6193c1b88f188067013c11280e107e2385c02e801120461744810803307c61dec807879d17020a14285405d84aa013a015c02b25b647ac1a98e17009e) (ReplayFast.packedGroup 6 0xc5d2810305662ee203fc003170a184c5c14075800600c2022c003008a299a02cc0030319005e00b8deb07ee3e4200bcf91002e02fc1ef8f76802f3dbc1f58f908027035c16f8df51f55000e066807500260a3c001801700b2028403f86350c66054a03ac07d0026000c0ab828f002e191c6f58de31b36312c2e8837680b3003418d4013812e004a00ec10700ea033a009c66d051e005c13f400989920012001c09d003a032c31b80a700fe18d4319815300fe18cc04e8003002e002403e804103de004c102400980fe18d49da826a80070334068800300fa37a40118071001213c457c40098136027c7c68861095e0162001c0d10012000c069869f002e02cc051827d0f364652059c049013a005c13f80b30195034e00b84af04e10346066836b0012000c04e80cd08ca093a066c0170199002600b8009019b09c4020809c8013005c004807d1f21002600b8e2f001208cc00b83e1013a2d3c81c4009802e08cc22f92690011031600080b8800b031405c8f4b07ca3f4c0108fd512160afc1268d831e763f2c2228005019a3992002c5f50476001494e40c5a52202e612a800d1bb500260018009075610ac823406d912201b492d80ac816f0ca48c140b5946a101492d8b56816300349a840ad8a3e0092055ca7b021501460aa805080271c0400940a98ace034204fc0172575024e7468bfe81230314070408588ce03ea034c8cf12c9018e244806880b315240c34057802208a2022c61314c9008630f8017157e006600b8021002209540088019230631c400b8031024e1484095401980320044948824d1aaa056c2ea8017074a498c5af4027829e064c18e831301b5008600680308033005c00f400d804200346768138801b33b400c8011004200341b38184801b0084676809b02e6009c006800100420064022804912da07bc0a4809b0022015c953801f0c86073c92d85670985009e0a2802706be0d840c582b102090036000800c808b011400c8063064e00840a6925b0a3e02d2022c01900c60c9c022802102da0144010801900c60c9c290814c808b006403183270042053434e8091010a0a3417e85eb0bb20164444851727da0112042c01900c60c9c0108091029a3164042406399da018a042c5170089018e19680198042442404980a900321a3c27a80630e9e027c9048a1d0e6e1cd4042846f04c609640a24063803202a427580932126036200cd10901521a3c00c873718e2027a00cc021029a051400c831f06220c740458584803300840a68001003204dc0af8dfd07d6380200cc02101521a340b9814522121a1c34780ad012600049a68c4503160d7c477813f062a006403140a981260084054814d028a02d409a80ab026e00fc65591e52586051c04d811919b608243a7920927da0f3a055c021015202d40a2814d063e0c4418e851d01162b32054c0930e6e435c0de8d5518e22e3a04fcd550d5a24ac133813a812700040f78093044e311404f925b0b51027e62285d90776116c007822101160ee2049c0010b5a0a346aa8409053a050c0e59339012617640f7409382761ab439a83b880cb0b3c168801b1995014623b80ea808b011405482af01e5011615682b117ad008601080170bba024c05b81588043005c04e801d0bba1ccc3328633008a0cfc010892e808b1ccc02280170b761ccc33286330286024c4bc80650bba191c0bf832d00a20bb42898aca8127000404e801d0e66005c03e85dd0cca0a3405880931a76003c94785e480cb027410c82a7012e01945504097802e0592032c2a700ca032423681df02ee2aac3998017070a0114332830d0c5620cc3e287e7089e0ef41df8d47154901961c2850306c2026c555400d801a0fdc01b405594c60acc0714049851e0db404b809b0306066c005818f0022015409c8273018202e4879809f0b2a11bc03280490bb2222419681510595027e09c90f30242264a048c16f02aa4b2a02ac09f06da025c04d8359061a1cd419483670122189c02a4091861a0d6404b836d013e0ca439a827306ce02ac38090f3053211bc12485b9012102ae04d846d024243cc02a409f86da025c04d819b06b20c3413983670652027c236805521e6264a02ac07d01560574096812b02661acc28f814b057a04bc92d8167024e156c19a802f22d6203402a409f86520db404b807d0136060c0cd818f0b2a027c0ae81270ab601842ca824f0a1606ac0698230813f063c0cd859501720304139800b002243cc2378065013e28748ca409f8022063c005819b018202e413990f300ca026c0c18249073e084c0c08091079e22248fd406581e20e9404f860900ca46fa04bc28f03364964018406180c20492044c487090a03b2024c049142a4652018c0890061016602c809680c7016403141938112074a055c089015500ee044803a805b022401641918112064a0a0c0890281063604484a68317022425041898112107a0c3c089039902f604480bc830b02240da418180b2296a032c05900c905ee02c83c082ef016463441738112213a0b8c089096505be04482d882cf02242c54163811215420b0c0890ee5057604489b682b70164160415981121baa0abc08907cd0556044889680a30224028415380b229e20a7c089121d0536044878e828b02248d3414380b2228a09fc059093904ee02c81a68273022441241338112))) (q (q (ReplayFast.packedGroup 6 0xa60148ac90a3e285a014c00d02062b1c92d80190d1a0414568402788920aec4854017802e1cdc6288017819e026c07e8027002e03ec071800306c2030c0114027802e038c0018ced019e03ec04d80fd06c203640668027066a008a013c0b7004d005e910803b0096454c07e8003019e0d8401c8029002e1fa4040855307160c3491580268097454c07e8003019e0d8406680d90fd2020492d811d0052005c2a980ff110620dc3d992152316037a01cd15301fa1acc07f86b1010200e4014803ba4b6047201cc3650151005e05f805d01c21cd401480ff0d66005c05f871f0da621043dd8849268e0202014c02906ce098c010827c8053005c05f80e9019a18bc01480230aba00e4040848521ed00e61b385671eb900a605f80e90c5e033407181670d4e008a00bc0cf00130d84001c0030012488405a4009801200a4159800322a6008492d804b001200a4159800322a6008400b851f013100a600180a70a3e009692d80148013000c92d81090a3e0452001c09b000600e400c8009002e043430980e4801333b40688003004a00240884025803208a2004c003001233b405a81e30136043401c835d0d66018c07240038136009400481e10072000c01486f50c5e2c1401d8afd0c261c7201dc02500760022014c02519da034400481e1007200a458286a715f900a601480388077156c57e4025804a00ec2a4865106da026c0738234807702d401c82b300e9009600c8009007200ec05a8c9506b243c440a87c7004a026c0ba80b500721a8c0d48556807731c401d404b81de005a012c03b0072480c05a82b3004900ee01d804b01362d22025c009007243c401d804d0ede02d415980390032012c00b404d902a1f1c01c8aad146206a467680b48097184c5a0403b801200e487888150f8e000c67680b5056632542588317007617ec1ac80390032005c13e861304c62d3201dc09b148500e60048521014d00b600f83f080130024055807480130a240168009000100b601d800901422adc2f7810b056237a2004c009005a0cac055402d8076002405080030216012c05a8727095a035443e9257014a2dac0d881b3018e2c040169209007212ec5a882010146095c5a2835904dd012e1958009801202e401dc10b00e228fa004c009032228fc1c9803a801300640258067000a00241f5809b1fca01fc1fe404b826e02e40af8a3e8077042c03880b50076089405080ab0006006402581c9000a035428f83ad014a024a025c0b5007602ac02580251601012e0858029014100ee0858ab7020201bc06240038926000c07240298076076406382ab0c5e01d491080b50e4e01c4249802924ae0d1c18682011f6a093428c8ab480770aac03a91530042026400b4039a1e60162012c4bb00b1003e92d809b004a003c543807101ed003e007802500ce147c011809f26a1009601c803b004a02e428f925b2442026c5e9831d16ed0096007803b004a089492d8011002e4d44007809f232a366c2e88c4b0ce60f6c6f18dd1197e4e6c36b403b83d201048bb4039801e026c01d80fd09260fc4020809b24b62a1c0078023013e0ebc6ef4025a442026c0008025009600e405c82fb1486026c9108001004a012c01c80b924b60c84026404ba4b6026c0254025a4b6026c012804b95ce147c5114025861a4884007809b0072009401d8a6701fa1c9c2f783510a6a077c09e8a7d188628ba012c09b24b648840258025009b147c5e9404b8a3e03da012c09b24b6003c01c8011002e0c34000810708da147c00a802501aa027c36f403980e60622015c09f02f9003e910802b0136036c07881e9004200e4026800f06ce496c39a93a900964d1c0cd807d0112217c8f4827f049e095413382930389003e06d80f103d2015c0258571217605ec8e48701001e0a1a02bc0db02260e1c1ad813700ae025a026c02124b206640cb82828097012c15980fd026a03da025c03b026a005201cc09d010900ae0f4802b00964ea2015c07d0136020c01c80db01e22f2c92c85490ace2f740158c3d17221f8410787f900f6328c04b404b8136036c0789209042243cc13280dd03d2159c3cf8123009603047da845f04920132015c09b14ce052c1bc8039010601f424681d901b603c45e5862d019249642a4856717ba30f41fd87e109ca1f740b5809706ce01ec131809502f23294108802b033a0294221827c820f1c941f841058c26005a044ccbf0345000e00180888133000c04c401580060052016c0030059040e001816c81f7000c0a040f580060c02079c00312d903c6001817281df000c32540ed800621da075c00302c5036e001815c8157000c05540d980060532069c003088d0346001812c819b000c09540cb8006189a05fc003023502ce00180ee814f000c52040a180062e0a048c00317bd02160018b8680ab000c532403b80062a6201cc00317c5007e001801e8063000c01d80390016004401884f5001a07d409f86c08077496c01cc0390016028201cc6a9001a00fc3b78cab10a200e40cc92590076000c36280030122021428980548123000c28e850f012100ee00180150076100c28b83a301e90286008861724b201d204fc09f0bb2168493480a11ca210d41f884291c9e2d3c1da40a18c22005c22084390cfe3e341f88b4f07be3dca04fc021002d019608f82f900c90276159810c812f) (ReplayFast.packedGroup 5 0x1482985a7000600241fb80151bb22dc465c401b8012001404640198012001401a4017801200146dd82df1be5005600480051b7d004e004800520b5003e0048005006e0b9416e8dae801b00240028db705be37ba004c00d000a004c006800f002a012400b8008801f00340078008801b00340028255049e005e12d801b05f249f4008827d02ea0d2497683a0801b00340028255049e17f417c86790bb2026c12d84110d21003600280170006001c018800d044a0a3403490e305ca0a8c0db400d8002001c008800d002e0014519817524f900360038031003200340018017000a25ac1728b248033001c00c8011002e00ca00cc0050006001c00b824f115a2af200bc017000a02c200bc007000a093c2fe8005049e096c00d82f9025219e435583a110d62ac415281ee802b00140094007800a001c009c3d90001001e12a800580264a440038005002a035a002c00500060b94475801580b60492009c0bd000f00841418005a52200140b48005002e06440248021000603cc00a8007002610c421f80790082007a009c3eb2025001e009821f053e2444216843905be3b749538006802b000c01093690c9200f40fd80bb013606e40f58161002a15a42688cdb003232e4012851f00b60f2c90480cc80330fac77a4015922232e4162400580c2064400b86490042000c02185d1007a07ec00c8015000a32e200cc00313720b6c1718ea8802f058400c8049002d00660b88161002f008449740058042019c00b800507d639a200bc1610042000c17180170e6a022c3569309004d005e065801f05ad005610b8902801f00440324009851a00060009221001a01ac0164001802a00040ed8017001a006492d800f00120074056400980020024007c00f002d007608180af091a013a00cc015002e496c28f80f8802f000c03580150002076c04d8103155202bc00b80ed15e6212c0288086802f000418e84b1218e03c200acced013603640008047002e077c511810301ea008c057848d010d0006000801d002a01b400e8001013600e402f40018002007401d81e10136034c006802900da03ac12e858d101e209c00c8055008a4a3200cc52100390006006809b003a03ac036803b03c2034c014804b005e156c0008055008a1a9c86886f5144a43ac623855680030074036803b0096156c014800d0136000400c856b01a641ec052802a8097026c5b7801c8077026c01d4015802a147402a403b80da020c0598039801a000400c8104803b000404d8be10122003400c810500d90006000802900e60072012c3ad01ae4c2400182df07a63ec2000c025005217bc000800d1bd10096012851f00a9)) (q (ReplayFast.packedGroup 3 0xc4417400d8062005402480030016005c0088009000a093c00982c5001e00341f48053011e00646c18770802f00243d740158062012400180110016003c00480130f5e0f8403b807c801f0024809400d80121052005c0150016000c00683f7001d0056051800d8092005c006801b007e00140f7824f002a142a00dc00526a1005e006800307ee0fac00d400d8062003200ac01104fe0a4419c83dc801b0124002824f002209fc0068213052604c2006c225000a414c2d3877b103e1ddc087800310c2093c2e68011003a0b7c1fb80151b5a366400b864d03fe19c408b8db9256a0cbc16382e925560f7c006401d844a) (ReplayFast.packedGroup 1 0x38001000600c4002400180160002002c005047208ec00940058012001400b8baf04821082005c00504aa000c005800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28078 : (runProg 6 (evenMask 217) (s28078,get4 s28078 0) p28078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28078 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,Z7714,(R u1 Z4 1)⟩,⟨Z917,Z4889,Z917,Z917⟩,⟨Z1885,(R Z5807 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2732 113),(R Z6826 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4068 u76 76) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5037 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2040,(R Z6115 u88 88),Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z6995,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z394,Z4470,Z394,Z394⟩,⟨Z1381,(R Z5427 u90 90),Z1381,Z1381⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨(R u127 Z3250 127),(R Z7313 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4739 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5580 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6648,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3496,(R Z7546 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R Z7751 u116 116),(R u65 Z28 65)⟩,⟨Z967,(R Z4934 u76 76),Z967,Z967⟩,⟨Z1928,Z5849,Z1928,Z1928⟩,⟨Z2790,(R Z6853 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),(R Z4120 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,Z5214,Z1187,Z1187⟩,⟨(R (R Z2078 u100 100) u102 102),Z6164,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3057 127),(R Z7034 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5473 u102 102),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6518,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3267 63),Z7379,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u78 Z720 78),Z4781,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5659,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),Z6721,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3555,Z7581,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,Z7806,(R u65 Z62 65)⟩,⟨(R u18 Z986 18),(R (R Z4976 u76 76) u90 90),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1944,Z5991,Z1944,Z1944⟩,⟨(R u127 Z2850 127),(R Z6898 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4322,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1247,Z5247,Z1247,Z1247⟩,⟨Z2116,Z6306,Z2116,Z2116⟩,⟨(R u127 Z3163 127),Z7105,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4618 u102 102),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1479,(R (R Z5512 u90 90) u102 102),Z1479,Z1479⟩,⟨Z2343,Z6556,Z2343,Z2343⟩,⟨Z3320,(R Z7489 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),(R Z4819 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R Z5720 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2536 113),(R Z6765 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3616,(R Z7630 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4014 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5007 u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2019,Z6058,Z2019,Z2019⟩,⟨Z2899,Z6972,Z2899,Z2899⟩⟩,⟨⟨Z353,(R Z4378 u90 90),Z353,Z353⟩,⟨(R u18 Z1299 18),Z5293,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2149 44),(R Z6366 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z3214 122),Z7131,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u44 Z581 44),Z4682,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1513,(R (R Z5554 u90 90) u102 102),Z1513,Z1513⟩,⟨(R Z2372 u14 14),Z6596,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3399,(R Z7520 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),Z4856,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5749,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2610 49),(R Z6797 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3682,Z7671,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,Z7728,(R u1 Z9 1)⟩,⟨(R Z938 u17 17),Z4897,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1896,(R Z5813 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2743 113),Z6832,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,(R Z4080 u76 76),Z194,Z194⟩,⟨Z1141,(R Z5042 u76 76),Z1141,Z1141⟩,⟨Z2044,Z6131,Z2044,Z2044⟩,⟨(R u122 Z2997 122),Z7002,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z402 u88 88),Z4488,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1392,(R Z5434 u102 102),Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6442,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7329 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4745 u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1627,(R Z5589 u102 102),Z1627,Z1627⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6668,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,(R Z7553 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7763 u116 116),(R u65 Z32 65)⟩,⟨(R u18 Z972 18),(R Z4959 u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1932,Z5857,Z1932,Z1932⟩,⟨(R Z2800 u102 102),Z6865,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4210,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1191,Z5219,Z1191,Z1191⟩,⟨(R (R Z2082 u100 100) u102 102),Z6244,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u124 (R u122 Z3101 122) 124),(R Z7082 u88 88),(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4542,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1429 124),(R Z5480 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2303,Z6535,Z2303,Z2303⟩,⟨(R u63 Z3274 63),(R Z7400 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4801,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5675 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6728 u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3574,Z7590,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R Z7827 u116 116),(R u65 Z68 65)⟩,⟨Z1004,(R Z4987 u76 76),Z1004,Z1004⟩,⟨Z1998,Z6000,Z1998,Z1998⟩,⟨Z2866,(R Z6947 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u15 Z309 15),Z4338,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,Z5261,Z1274,Z1274⟩,⟨Z2131,Z6328,Z2131,Z2131⟩,⟨Z3175,Z7111,Z3175,Z3175⟩⟩,⟨⟨Z512,Z4634,Z512,Z512⟩,⟨Z1491,(R Z5520 u90 90),Z1491,Z1491⟩,⟨Z2348,Z6562,Z2348,Z2348⟩,⟨Z3326,(R (R Z7498 u88 88) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),Z4827,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),Z5728,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2542 49),Z6769,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3620,Z7643,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z147,Z4026,Z147,Z147⟩,⟨(R u86 Z1057 86),(R (R Z5021 u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2028,Z6068,Z2028,Z2028⟩,⟨(R Z2909 u88 88),(R Z6979 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z372,(R Z4406 u90 90),Z372,Z372⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨(R u122 Z2168 122),(R Z6374 u88 88),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3221 122),(R Z7142 u116 116),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z632 15),Z4694,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u86 Z1535 86),(R Z5561 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2380,Z6615,Z2380,Z2380⟩,⟨Z3434,(R Z7525 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4870 u102 102),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u36 Z1831 36),(R Z5791 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2635 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3688,Z7689,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R Z7738 u116 116),(R u65 Z20 65)⟩,⟨Z949,(R Z4922 u76 76),Z949,Z949⟩,⟨(R Z1918 u102 102),Z5828,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,Z6837,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),(R Z4096 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R Z5047 u76 76),Z1167,Z1167⟩,⟨(R u36 Z2048 36),Z6138,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z7013 u116 116),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨Z1396,Z5450,Z1396,Z1396⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6484 u116 116),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3258 127),Z7346,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 Z712 78),(R Z4750 u76 76),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1631,Z5607,Z1631,Z1631⟩,⟨Z2495,Z6695,Z2495,Z2495⟩,⟨Z3536,(R (R Z7564 u88 88) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7778,(R u1 Z37 1)⟩,⟨Z977,(R (R Z4966 u76 76) u90 90),Z977,Z977⟩,⟨Z1936,Z5954,Z1936,Z1936⟩,⟨(R u63 Z2826 63),(R Z6887 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4232,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1201,(R Z5224 u90 90),Z1201,Z1201⟩,⟨Z2095,Z6255,Z2095,Z2095⟩,⟨(R u63 Z3127 63),(R Z7087 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z469,(R Z4590 u102 102),Z469,Z469⟩,⟨Z1452,Z5490,Z1452,Z1452⟩,⟨Z2326,Z6540,Z2326,Z2326⟩,⟨(R u127 Z3294 127),Z7425,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4807,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1737,Z5683,Z1737,Z1737⟩,⟨(R u113 Z2528 113),Z6736,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3582,(R Z7602 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z4993 u76 76) u102 102),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2003,(R Z6020 u116 116),Z2003,Z2003⟩,⟨Z2878,(R Z6955 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z334 79),Z4350,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),Z5267,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,(R Z6352 u88 88),Z2136,Z2136⟩,⟨(R Z3198 u58 58),Z7116,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),Z4656,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R Z5528 u90 90),Z1495,Z1495⟩,⟨Z2353,Z6576,Z2353,Z2353⟩,⟨Z3352,(R Z7508 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),Z4838,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1819 36),Z5735,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6779 u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3641,Z7648,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4036,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1075,(R (R Z5025 u76 76) u102 102),Z1075,Z1075⟩,⟨Z2032,Z6088,Z2032,Z2032⟩,⟨(R u49 Z2932 49),Z6984,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z377,Z4422,Z377,Z377⟩,⟨Z1357,Z5307,Z1357,Z1357⟩,⟨Z2180,(R Z6394 u88 88),Z2180,Z2180⟩,⟨(R u63 Z3235 63),(R Z7155 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4712,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u78 Z1542 78),(R Z5567 u90 90),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u78 Z2387 78),(R Z6620 u116 116),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3464,(R Z7532 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4875 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5797 u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2669 u60 60),Z6811,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3704,(R Z7694 u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,Z7744,(R u65 Z24 65)⟩,⟨Z962,(R (R Z4928 u76 76) u102 102),Z962,Z962⟩,⟨Z1923,Z5840,Z1923,Z1923⟩,⟨(R Z2778 u22 22),(R Z6845 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4106 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R Z5055 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2065,Z6155,Z2065,Z2065⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7020,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4524,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5458,Z1402,Z1402⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6502,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3262 127),Z7355,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u78 Z716 78),Z4773,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1656 u88 88),(R Z5622 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2504,Z6713,Z2504,Z2504⟩,⟨Z3545,Z7571,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3874,(R Z7794 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z982 18),(R (R Z4972 u76 76) u90 90),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1940,Z5968,Z1940,Z1940⟩,⟨(R u127 Z2841 127),Z6892,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4242,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨(R Z1205 u22 22),(R Z5232 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2107,Z6272,Z2107,Z2107⟩,⟨(R u127 Z3152 127),Z7098,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4600 u102 102),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1469,Z5503,Z1469,Z1469⟩,⟨Z2330,Z6547,Z2330,Z2330⟩,⟨(R u127 Z3298 127),Z7446,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4813 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),Z5706,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),Z6740,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3595,Z7610,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,(R (R Z5003 u76 76) u102 102),Z1037,Z1037⟩,⟨Z2009,Z6040,Z2009,Z2009⟩,⟨Z2883,Z6961,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z343 79),Z4360,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,(R Z5282 u102 102),Z1289,Z1289⟩,⟨Z2141,(R Z6360 u88 88),Z2141,Z2141⟩,⟨(R u122 Z3208 122),(R Z7125 u116 116),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4672,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5538 u90 90),Z1500,Z1500⟩,⟨Z2360,(R Z6590 u116 116),Z2360,Z2360⟩,⟨Z3380,(R Z7514 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z763 15),(R Z4850 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5742,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6793 u88 88),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3668,(R Z7657 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z173,(R Z4054 u76 76),Z173,Z173⟩,⟨(R u86 Z1122 86),(R Z5032 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u36 Z2036 36),Z6096,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6990,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z383,Z4452,Z383,Z383⟩,⟨Z1369,(R Z5419 u90 90),Z1369,Z1369⟩,⟨(R u44 Z2191 44),Z6412,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3244 63),(R Z7304 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4734 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,Z6640,Z2401,Z2401⟩,⟨Z3489,(R Z7539 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4883,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1871,(R Z5802 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z6816,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3735,Z7706,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R Z7715 u116 116),(R u1 Z5 1)⟩,⟨Z922,Z4890,Z922,Z922⟩,⟨Z1892,(R Z5808 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2733 113),Z6829,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4072 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5038 u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u36 Z2041 36),Z6118,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2958 113),Z6997,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z397,Z4472,Z397,Z397⟩,⟨Z1388,(R Z5428 u90 90),Z1388,Z1388⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,⟨(R u127 Z3251 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4740 u76 76),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5581 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6660,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3498,(R Z7548 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7752,(R u65 Z29 65)⟩,⟨Z969,(R Z4936 u76 76),Z969,Z969⟩,⟨Z1929,Z5851,Z1929,Z1929⟩,⟨(R u86 Z2792 86),Z6854,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z244,Z4194,Z244,Z244⟩,⟨Z1188,Z5215,Z1188,Z1188⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6238 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3061 127),(R Z7065 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1420 u60 60),(R Z5474 u102 102),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6524 u116 116),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u63 Z3268 63),(R Z7380 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u78 Z721 78),Z4783,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z6723,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3560,(R Z7585 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R Z7812 u116 116),(R u65 Z63 65)⟩,⟨Z988,(R (R Z4978 u76 76) u90 90),Z988,Z988⟩,⟨Z1948,Z5992,Z1948,Z1948⟩,⟨(R u127 Z2852 127),Z6899,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨Z1248,(R Z5249 u102 102),Z1248,Z1248⟩,⟨Z2122,Z6310,Z2122,Z2122⟩,⟨(R u127 Z3164 127),Z7108,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u78 Z492 78),Z4624,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1480,(R Z5514 u90 90),Z1480,Z1480⟩,⟨Z2344,(R Z6558 u116 116),Z2344,Z2344⟩,⟨Z3321,(R Z7490 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z747 79),(R Z4822 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z5721 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z6766,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3617,Z7633,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4018,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R Z5008 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2024,Z6062,Z2024,Z2024⟩,⟨(R Z2906 u116 116),Z6973,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z365,(R Z4380 u90 90),Z365,Z365⟩,⟨(R u18 Z1302 18),Z5294,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2151 44),(R Z6368 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u122 Z3215 122),(R Z7134 u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z586,Z4684,Z586,Z586⟩,⟨(R u86 Z1528 86),(R (R Z5555 u90 90) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2375,Z6604,Z2375,Z2375⟩,⟨Z3412,(R Z7522 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z768 15),Z4858,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1828 36),Z5751,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2632 113),(R Z6798 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3683,Z7683,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7730 u116 116),(R u1 Z12 1)⟩,⟨(R Z939 u17 17),Z4898,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1897,(R Z5815 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6833,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4086 u76 76) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R Z5043 u76 76),Z1142,Z1142⟩,⟨Z2045,Z6132,Z2045,Z2045⟩,⟨(R u124 (R u122 Z3002 122) 124),(R Z7006 u116 116),(R u124 (R u122 Z3002 122) 124),(R u124 (R u122 Z3002 122) 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4494,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1393,Z5440,Z1393,Z1393⟩,⟨(R Z2240 u108 108),Z6455,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3255 127),Z7330,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4746 u76 76),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1628,(R Z5599 u102 102),Z1628,Z1628⟩,⟨Z2454,(R Z6690 u116 116),Z2454,Z2454⟩,⟨Z3519,(R (R Z7554 u88 88) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,Z7764,(R u65 Z34 65)⟩,⟨(R u18 Z973 18),(R Z4962 u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1933,Z5859,Z1933,Z1933⟩,⟨Z2806,(R Z6866 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R Z269 u14 14),(R Z4218 u102 102),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1192,Z5221,Z1192,Z1192⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R u124 (R u122 Z3110 122) 124),(R Z7083 u88 88),(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩⟩,⟨⟨Z455,Z4544,Z455,Z455⟩,⟨(R u124 Z1438 124),Z5481,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2304,Z6536,Z2304,Z2304⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7404 u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4802,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5676 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6729,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3575,(R Z7594 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7828,(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4988 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1999,Z6016,Z1999,Z1999⟩,⟨Z2871,(R Z6949 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),Z4342,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,Z5262,Z1277,Z1277⟩,⟨Z2133,Z6334,Z2133,Z2133⟩,⟨Z3177,Z7112,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4638,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R Z5521 u90 90),Z1492,Z1492⟩,⟨Z2349,Z6563,Z2349,Z2349⟩,⟨Z3327,(R Z7502 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4829 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z5731,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2544 49),Z6770,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3632,Z7644,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4028,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u86 Z1058 86),(R (R Z5022 u76 76) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2029,Z6072,Z2029,Z2029⟩,⟨(R (R Z2910 u88 88) u116 116),Z6980,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z374,(R Z4408 u90 90),Z374,Z374⟩,⟨Z1345,Z5303,Z1345,Z1345⟩,⟨(R u122 Z2170 122),(R Z6380 u88 88),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3222 122),Z7146,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4696,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u78 Z1536 78),(R Z5562 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2381 78),Z6616,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3437,(R Z7527 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z792 79),(R Z4871 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5792 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2636 113),(R Z6804 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3697,Z7690,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7739,(R u65 Z21 65)⟩,⟨Z950,(R (R Z4923 u76 76) u90 90),Z950,Z950⟩,⟨(R Z1919 u102 102),Z5832,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2767,Z6839,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z225 65),(R Z4098 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,(R Z5050 u76 76),Z1168,Z1168⟩,⟨(R u36 Z2049 36),Z6140,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3018,Z7014,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R Z4518 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,Z5451,Z1397,Z1397⟩,⟨(R u44 Z2246 44),Z6494,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3259 127),(R Z7350 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z713 78),Z4769,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R Z1653 u88 88),(R Z5618 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2501 u108 108),Z6696,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3538,Z7567,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3866,(R Z7779 u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨Z979,(R (R Z4967 u76 76) u90 90),Z979,Z979⟩,⟨Z1937,Z5955,Z1937,Z1937⟩,⟨(R u127 Z2834 127),Z6888,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z4234,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1202,(R (R Z5226 u90 90) u102 102),Z1202,Z1202⟩,⟨Z2096,Z6256,Z2096,Z2096⟩,⟨(R u63 Z3128 63),(R Z7088 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z473,(R Z4594 u102 102),Z473,Z473⟩,⟨Z1454,Z5491,Z1454,Z1454⟩,⟨Z2327,Z6542,Z2327,Z2327⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7437,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4809,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5689,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),Z6737,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3589,Z7603,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4997 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2004,Z6023,Z2004,Z2004⟩,⟨Z2880,(R (R Z6956 u88 88) u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z335 79),Z4354,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R Z5278 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),(R Z6356 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3199 u58 58),Z7118,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),Z4658,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R Z5529 u90 90),Z1496,Z1496⟩,⟨Z2354,Z6579,Z2354,Z2354⟩,⟨Z3357,(R (R Z7509 u88 88) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R Z4840 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5737,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6783,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3661,(R Z7649 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4038,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 Z1110 86),(R (R Z5026 u76 76) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2033,(R Z6090 u116 116),Z2033,Z2033⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6986,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z378,Z4426,Z378,Z378⟩,⟨Z1362,Z5309,Z1362,Z1362⟩,⟨(R u122 Z2181 122),(R Z6396 u88 88),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3237 63),Z7156,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4718,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5568 u90 90),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u78 Z2390 78),Z6622,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3465,(R Z7535 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4876,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5798 u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2700,Z6812,Z2700,Z2700⟩,⟨Z3726,Z7695,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7745 u116 116),(R u65 Z25 65)⟩,⟨Z963,(R Z4930 u76 76),Z963,Z963⟩,⟨Z1925,Z5843,Z1925,Z1925⟩,⟨Z2781,Z6846,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),(R Z4108 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R Z5208 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2066,(R Z6158 u116 116),Z2066,Z2066⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7025,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4528,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1405,Z5460,Z1405,Z1405⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6504,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3263 127),(R Z7359 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4775 u102 102),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R Z1657 u88 88),(R Z5624 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2505 u108 108),(R Z6717 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3546,Z7572,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7799,(R u1 Z42 1)⟩,⟨(R u18 Z983 18),(R (R Z4973 u76 76) u90 90),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1941,(R Z5974 u88 88),Z1941,Z1941⟩,⟨(R u127 Z2846 127),Z6893,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u78 Z284 78),Z4250,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1235,(R Z5234 u90 90),Z1235,Z1235⟩,⟨Z2108,Z6280,Z2108,Z2108⟩,⟨(R u127 Z3153 127),Z7100,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4606 u102 102),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1470,Z5505,Z1470,Z1470⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨(R u127 Z3299 127),(R Z7450 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4814 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),(R Z5717 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),Z6742,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,(R Z5004 u76 76),Z1038,Z1038⟩,⟨Z2010,Z6042,Z2010,Z2010⟩,⟨Z2884,Z6962,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z344 79),Z4366,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1290 18),(R Z5284 u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2143,(R Z6362 u88 88),Z2143,Z2143⟩,⟨(R u122 Z3209 122),Z7128,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4676,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1501,(R Z5539 u90 90),Z1501,Z1501⟩,⟨Z2362,(R Z6591 u116 116),Z2362,Z2362⟩,⟨Z3392,(R Z7515 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z764 15),Z4852,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1824 36),Z5743,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2594,(R Z6794 u88 88),Z2594,Z2594⟩,⟨Z3670,Z7660,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z179,(R Z4056 u76 76),Z179,Z179⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5033 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u36 Z2037 36),Z6108,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2952 113),Z6992,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z386,Z4454,Z386,Z386⟩,⟨Z1370,(R Z5420 u90 90),Z1370,Z1370⟩,⟨(R u44 Z2197 44),Z6414,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3247 63),(R Z7307 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4736 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5574 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6642 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3491,(R Z7542 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4885,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1873,(R Z5803 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2719 49),Z6818,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3738,Z7708,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3747,Z7716,(R u1 Z7 1)⟩,⟨Z934,Z4891,Z934,Z934⟩,⟨Z1893,(R Z5810 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2738 113),Z6830,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4076 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1129,(R Z5039 u76 76),Z1129,Z1129⟩,⟨(R u36 Z2042 36),Z6126,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u124 (R u122 Z2992 122) 124),(R Z6998 u116 116),(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4478 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1389,(R Z5430 u90 90),Z1389,Z1389⟩,⟨(R Z2236 u108 108),(R Z6438 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3252 127),Z7321,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z4742 u76 76) u102 102),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1606,(R Z5583 u90 90),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6663 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3500,(R (R Z7549 u88 88) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R Z7756 u116 116),(R u65 Z30 65)⟩,⟨Z970,(R Z4955 u76 76),Z970,Z970⟩,⟨Z1930,Z5853,Z1930,Z1930⟩,⟨(R u86 Z2794 86),(R Z6860 u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z247,Z4202,Z247,Z247⟩,⟨Z1189,Z5216,Z1189,Z1189⟩,⟨(R Z2080 u102 102),(R Z6240 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3062 127),Z7073,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4538,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,(R Z5477 u102 102),Z1425,Z1425⟩,⟨Z2295,Z6526,Z2295,Z2295⟩,⟨(R u63 Z3272 63),(R Z7385 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4799 u90 90),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),Z6724,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3566,Z7588,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7813,(R u65 Z65 65)⟩,⟨Z989,(R Z4980 u76 76),Z989,Z989⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨Z2855,Z6919,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z4328,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1259 u17 17),Z5255,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2125,Z6312,Z2125,Z2125⟩,⟨(R u127 Z3165 127),Z7109,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4628,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1482,(R Z5517 u90 90),Z1482,Z1482⟩,⟨Z2345,(R Z6559 u116 116),Z2345,Z2345⟩,⟨Z3324,(R Z7491 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4823 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R Z5722 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2538 113),Z6767,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3618,Z7636,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R Z5009 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2025,Z6063,Z2025,Z2025⟩,⟨(R (R Z2907 u88 88) u116 116),Z6974,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z366,(R Z4396 u90 90),Z366,Z366⟩,⟨(R u18 Z1305 18),Z5295,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2154,(R Z6370 u88 88),Z2154,Z2154⟩,⟨(R u122 Z3216 122),Z7135,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z618,Z4690,Z618,Z618⟩,⟨(R u78 Z1529 78),(R (R Z5556 u90 90) u102 102),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2377,Z6608,Z2377,Z2377⟩,⟨Z3417,(R Z7523 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4868 u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5789 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2633 113),(R Z6799 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3684,(R Z7685 u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3760,Z7733,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z940 u17 17),Z4900,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1911,Z5817,Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6835,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4087 u76 76) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1153,(R Z5044 u76 76),Z1153,Z1153⟩,⟨Z2046,Z6134,Z2046,Z2046⟩,⟨(R u124 (R u122 Z3003 122) 124),Z7009,(R u124 (R u122 Z3003 122) 124),(R u124 (R u122 Z3003 122) 124)⟩⟩,⟨⟨(R Z404 u88 88),Z4498,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1394,Z5443,Z1394,Z1394⟩,⟨Z2241,Z6460,Z2241,Z2241⟩,⟨(R u127 Z3256 127),(R Z7340 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4747 u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1629,Z5604,Z1629,Z1629⟩,⟨Z2478,(R Z6691 u116 116),Z2478,Z2478⟩,⟨Z3524,(R (R Z7561 u88 88) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R Z7766 u116 116),Z35⟩,⟨(R u18 Z974 18),(R Z4963 u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1934,Z5863,Z1934,Z1934⟩,⟨(R u63 Z2814 63),(R Z6878 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4226,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1199,(R Z5222 u90 90),Z1199,Z1199⟩,⟨Z2084,Z6248,Z2084,Z2084⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),(R Z7085 u88 88),(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨Z459,Z4550,Z459,Z459⟩,⟨(R (R Z1441 u76 76) u90 90),Z5488,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2318,Z6538,Z2318,Z2318⟩,⟨(R u127 Z3292 127),Z7412,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4804 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R Z5677 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R Z6734 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3578,Z7595,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3886,(R Z7830 u116 116),(R Z87 u82 82)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4990 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2001,(R Z6018 u116 116),Z2001,Z2001⟩,⟨Z2872,(R Z6950 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z328 79),Z4344,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,Z5264,Z1280,Z1280⟩,⟨Z2134,(R Z6338 u116 116),Z2134,Z2134⟩,⟨Z3185,Z7114,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z519 15),Z4646,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,(R (R Z5523 u90 90) u102 102),Z1493,Z1493⟩,⟨Z2350,Z6564,Z2350,Z2350⟩,⟨Z3335,(R Z7504 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z752 79),Z4831,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),Z5732,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6772,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3637,Z7645,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4030,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u86 Z1059 86),(R (R Z5023 u76 76) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2030,Z6076,Z2030,Z2030⟩,⟨(R (R Z2911 u88 88) u116 116),Z6982,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z375,(R Z4410 u90 90),Z375,Z375⟩,⟨Z1355,Z5304,Z1355,Z1355⟩,⟨(R u122 Z2172 122),(R Z6388 u88 88),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3227,(R Z7149 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4698,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z5563 u90 90),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R u78 Z2384 78),(R Z6618 u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3439,(R (R Z7528 u88 88) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z793 79),(R Z4872 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5793 u102 102),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2645 u116 116),Z6808,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3699,Z7691,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,Z7741,(R u65 Z22 65)⟩,⟨Z952,(R Z4924 u76 76),Z952,Z952⟩,⟨(R Z1920 u102 102),Z5834,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2775 u22 22),Z6840,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4100 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R Z5051 u76 76),Z1174,Z1174⟩,⟨Z2050,Z6148,Z2050,Z2050⟩,⟨(R u63 Z3037 63),Z7018,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4520 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,(R Z5455 u102 102),Z1399,Z1399⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6495,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3260 127),Z7353,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4770 u90 90),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R Z1654 u88 88),(R Z5620 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2502 u108 108),(R Z6703 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3540,Z7568,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7791 u116 116),(R u1 Z39 1)⟩,⟨Z980,(R (R Z4968 u76 76) u90 90),Z980,Z980⟩,⟨Z1938,Z5958,Z1938,Z1938⟩,⟨(R u127 Z2837 127),Z6889,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u78 Z275 78),Z4238,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1203 u22 22),(R Z5229 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2102,Z6260,Z2102,Z2102⟩,⟨(R u63 Z3140 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z475,(R Z4596 u102 102),Z475,Z475⟩,⟨Z1464,Z5493,Z1464,Z1464⟩,⟨Z2328,Z6543,Z2328,Z2328⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7444,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4810,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5694,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),Z6738,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3591,Z7608,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4998 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2006,Z6030,Z2006,Z2006⟩,⟨Z2881,(R Z6957 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z340 79),Z4356,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R Z5280 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),(R Z6358 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3200 u58 58),Z7119,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4660,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R (R Z5533 u90 90) u102 102),Z1497,Z1497⟩,⟨Z2356,Z6580,Z2356,Z2356⟩,⟨Z3372,(R Z7510 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z757 79),Z4846,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1821 36),Z5739,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6784,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3665,Z7650,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4040,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u86 Z1111 86),(R (R Z5028 u76 76) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2034,(R Z6091 u116 116),Z2034,Z2034⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6988,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z379,Z4438,Z379,Z379⟩,⟨Z1364,Z5311,Z1364,Z1364⟩,⟨(R u122 Z2182 122),Z6406,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3238 63),(R Z7170 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4720,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5569 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u78 Z2393 78),Z6623,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3467,(R (R Z7536 u88 88) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4878,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1837 36),(R Z5799 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2706 49),Z6814,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3729,Z7697,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,Z7746,(R u65 Z26 65)⟩,⟨Z964,(R Z4931 u76 76),Z964,Z964⟩,⟨Z1926,Z5844,Z1926,Z1926⟩,⟨(R u86 Z2783 86),Z6849,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4110 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),Z5211,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2076,(R Z6160 u116 116),Z2076,Z2076⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7031 u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4530,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5461,Z1406,Z1406⟩,⟨(R u44 Z2255 44),Z6510,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3264,(R Z7367 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u78 Z718 78),Z4777,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5649,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),Z6718,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3547,(R Z7575 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3876,(R Z7800 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z984 18),(R (R Z4974 u76 76) u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1942,Z5978,Z1942,Z1942⟩,⟨(R u127 Z2847 127),Z6894,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4314 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1236,Z5236,Z1236,Z1236⟩,⟨Z2110,(R Z6282 u116 116),Z2110,Z2110⟩,⟨(R u127 Z3154 127),Z7101,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z483,(R Z4608 u102 102),Z483,Z483⟩,⟨Z1471,Z5507,Z1471,Z1471⟩,⟨Z2340,Z6554,Z2340,Z2340⟩,⟨(R u127 Z3300 127),(R Z7458 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4815 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5718 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z6745 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3614,(R Z7615 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5005 u76 76),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2015,(R Z6046 u88 88),Z2015,Z2015⟩,⟨Z2885,(R Z6968 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z346 79),(R Z4370 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1293 18),Z5285,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2145,(R Z6363 u88 88),Z2145,Z2145⟩,⟨(R u122 Z3210 122),Z7129,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z579,Z4678,Z579,Z579⟩,⟨Z1504,(R (R Z5552 u90 90) u102 102),Z1504,Z1504⟩,⟨Z2365,(R Z6592 u116 116),Z2365,Z2365⟩,⟨Z3395,(R Z7518 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),Z4853,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1825 36),Z5746,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2597 49),(R Z6795 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3672,Z7665,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4062 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5035 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2038,Z6110,Z2038,Z2038⟩,⟨(R u113 Z2953 113),Z6993,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,Z4456,Z390,Z390⟩,⟨Z1375,(R (R Z5422 u90 90) u102 102),Z1375,Z1375⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨(R u127 Z3248 127),(R Z7308 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4737 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5577 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6643 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3493,(R (R Z7543 u88 88) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4886,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1874,(R Z5804 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2727 113),Z6819,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3739,(R Z7709 u116 116),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z7727 u116 116),(R u1 Z8 1)⟩,⟨Z935,Z4894,Z935,Z935⟩,⟨Z1894,(R Z5811 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2739 113),Z6831,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4078 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1130,(R Z5041 u76 76),Z1130,Z1130⟩,⟨(R u36 Z2043 36),Z6130,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u124 (R u122 Z2994 122) 124),Z6999,(R u124 (R u122 Z2994 122) 124),(R u124 (R u122 Z2994 122) 124)⟩⟩,⟨⟨Z401,Z4482,Z401,Z401⟩,⟨Z1390,Z5432,Z1390,Z1390⟩,⟨(R Z2237 u108 108),(R Z6440 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3253 127),Z7322,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z707 78),(R Z4744 u76 76),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1617,(R Z5585 u90 90),Z1617,Z1617⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3510,(R Z7550 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,Z7757,(R u65 Z31 65)⟩,⟨(R u18 Z971 18),(R (R Z4957 u76 76) u102 102),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1931,Z5854,Z1931,Z1931⟩,⟨(R u86 Z2797 86),Z6861,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z260,Z4206,Z260,Z260⟩,⟨Z1190,Z5218,Z1190,Z1190⟩,⟨(R Z2081 u100 100),Z6242,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3063 127),Z7076,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4540,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u124 Z1427 124),(R Z5478 u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2300,Z6534,Z2300,Z2300⟩,⟨(R u63 Z3273 63),(R Z7392 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z723 78),Z4800,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5673 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),Z6727,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3572,Z7589,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7815 u116 116),(R u65 Z66 65)⟩,⟨Z995,(R (R Z4982 u76 76) u102 102),Z995,Z995⟩,⟨Z1978,Z5996,Z1978,Z1978⟩,⟨Z2859,(R Z6929 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),(R Z4334 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1261 u17 17),(R Z5259 u102 102),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2130,Z6316,Z2130,Z2130⟩,⟨(R u127 Z3166 127),Z7110,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4630,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1490,(R Z5518 u90 90),Z1490,Z1490⟩,⟨Z2347,(R Z6560 u116 116),Z2347,Z2347⟩,⟨Z3325,(R Z7494 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4825 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5724 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2540 113),Z6768,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3619,(R Z7640 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,⟨(R u86 Z1053 86),(R Z5011 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2027,Z6064,Z2027,Z2027⟩,⟨(R (R Z2908 u88 88) u116 116),Z6978,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z369,(R Z4400 u90 90),Z369,Z369⟩,⟨(R Z1311 u58 58),Z5297,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2167,(R Z6372 u88 88),Z2167,Z2167⟩,⟨(R u122 Z3220 122),Z7137,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4692,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5558 u90 90) u102 102),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u78 Z2378 78),Z6614,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3418,(R Z7524 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4869 u102 102),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u36 Z1830 36),(R Z5790 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2634 113),(R Z6802 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3686,Z7688,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7734,(R u65 Z19 65)⟩,⟨Z948,Z4902,Z948,Z948⟩,⟨Z1912,Z5824,Z1912,Z1912⟩,⟨Z2750,(R Z6836 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4088 u76 76) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1154,(R Z5046 u76 76),Z1154,Z1154⟩,⟨(R u36 Z2047 36),Z6136,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u124 (R u122 Z3005 122) 124),Z7012,(R u124 (R u122 Z3005 122) 124),(R u124 (R u122 Z3005 122) 124)⟩⟩,⟨⟨(R Z405 u88 88),Z4502,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1395,Z5447,Z1395,Z1395⟩,⟨(R u44 Z2243 44),Z6464,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3257 127),Z7344,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4748 u76 76),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1630,Z5605,Z1630,Z1630⟩,⟨Z2494,(R Z6692 u116 116),Z2494,Z2494⟩,⟨Z3525,(R Z7562 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7774,(R u1 Z36 1)⟩,⟨Z976,(R Z4965 u76 76),Z976,Z976⟩,⟨Z1935,Z5865,Z1935,Z1935⟩,⟨(R u63 Z2815 63),(R Z6881 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4230,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1200,(R Z5223 u90 90),Z1200,Z1200⟩,⟨Z2089,Z6254,Z2089,Z2089⟩,⟨Z3124,(R Z7086 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z462,Z4552,Z462,Z462⟩,⟨Z1447,Z5489,Z1447,Z1447⟩,⟨Z2319,Z6539,Z2319,Z2319⟩,⟨(R u127 Z3293 127),Z7413,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4806,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1723 36),(R Z5679 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2527 113),Z6735,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3579,Z7601,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,(R Z3974 u76 76),(R Z7849 u116 116),Z88⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4991 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2002,(R Z6019 u116 116),Z2002,Z2002⟩,⟨Z2875,(R Z6951 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z331 79),Z4348,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),Z5265,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,Z6342,Z2135,Z2135⟩,⟨Z3197,(R Z7115 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),Z4652,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R Z5525 u90 90),Z1494,Z1494⟩,⟨Z2351,Z6572,Z2351,Z2351⟩,⟨Z3341,(R Z7506 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z753 79),Z4835,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z5734,Z1817,Z1817⟩,⟨(R u49 Z2547 49),(R Z6776 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,Z7646,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,Z4034,Z158,Z158⟩,⟨Z1063,(R (R Z5024 u76 76) u102 102),Z1063,Z1063⟩,⟨(R u36 Z2031 36),Z6079,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2912,Z6983,Z2912,Z2912⟩⟩,⟨⟨Z376,(R Z4418 u90 90),Z376,Z376⟩,⟨Z1356,Z5306,Z1356,Z1356⟩,⟨(R u122 Z2179 122),(R (R Z6390 u88 88) u116 116),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3234 63),Z7150,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4710,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u86 Z1541 86),(R Z5566 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2386,(R Z6619 u116 116),Z2386,Z2386⟩,⟨Z3460,(R Z7529 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z794 79),(R Z4873 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1834 36),(R Z5796 u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2666 36),Z6809,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3703,Z7693,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,Z7742,(R u65 Z23 65)⟩,⟨Z961,(R Z4926 u76 76),Z961,Z961⟩,⟨(R Z1922 u102 102),Z5839,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2776 u22 22),Z6841,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4104 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z5053 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2064,Z6154,Z2064,Z2064⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7019 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4522,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,Z5457,Z1400,Z1400⟩,⟨(R u44 Z2249 44),Z6500,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3261 127),Z7354,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4772,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1655,(R Z5621 u102 102),Z1655,Z1655⟩,⟨(R Z2503 u108 108),(R Z6704 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3542,Z7569,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7792,(R u1 Z40 1)⟩,⟨(R u18 Z981 18),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1939,Z5960,Z1939,Z1939⟩,⟨(R u127 Z2840 127),Z6891,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4240,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1204 u22 22),(R Z5231 u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2105,Z6264,Z2105,Z2105⟩,⟨(R u127 Z3151 127),Z7097,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4598 u102 102),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1465,Z5496,Z1465,Z1465⟩,⟨Z2329,Z6544,Z2329,Z2329⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7445,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4812,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5704,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),Z6739,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3593,(R Z7609 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R Z5001 u76 76),Z1023,Z1023⟩,⟨Z2007,Z6031,Z2007,Z2007⟩,⟨Z2882,Z6959,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z341 79),Z4358,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z5281 u102 102),Z1287,Z1287⟩,⟨(R u44 Z2140 44),(R Z6359 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3201,Z7121,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),Z4664,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5535 u90 90),Z1499,Z1499⟩,⟨Z2359,Z6588,Z2359,Z2359⟩,⟨Z3378,(R Z7512 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z758,Z4848,Z758,Z758⟩,⟨(R u36 Z1822 36),Z5740,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2573 113),(R Z6790 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3666,Z7652,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z162,Z4046,Z162,Z162⟩,⟨(R u86 Z1112 86),(R Z5030 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u36 Z2035 36),(R Z6092 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6989 u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z380,Z4444,Z380,Z380⟩,⟨Z1366,(R Z5418 u90 90),Z1366,Z1366⟩,⟨(R Z2184 u108 108),Z6410,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3239 63),(R Z7293 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4726,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5571 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2395 u102 102),Z6624,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3488,(R Z7537 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4879,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5801 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2707 49),(R Z6815 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3733,(R Z7702 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,Z7750,(R u65 Z27 65)⟩,⟨Z966,(R Z4933 u76 76),Z966,Z966⟩,⟨Z1927,Z5847,Z1927,Z1927⟩,⟨(R u86 Z2788 86),Z6852,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4118 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R Z5213 u102 102),Z1181,Z1181⟩,⟨(R (R Z2077 u100 100) u102 102),Z6162,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z3056 127),Z7032,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4532,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z5463,Z1408,Z1408⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6512,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3266 63),(R Z7374 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u78 Z719 78),Z4780,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5654 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2510 49),Z6720,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3553,Z7576,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3877,Z7801,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z985 18),(R (R Z4975 u76 76) u90 90),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1943,Z5990,Z1943,Z1943⟩,⟨(R u127 Z2849 127),Z6895,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4318,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1242,(R Z5238 u102 102),Z1242,Z1242⟩,⟨Z2113,Z6298,Z2113,Z2113⟩,⟨(R u127 Z3162 127),(R Z7104 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4610 u102 102),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1478,(R Z5510 u90 90),Z1478,Z1478⟩,⟨Z2342,Z6555,Z2342,Z2342⟩,⟨Z3317,(R Z7465 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4817 u90 90) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1770 36),(R Z5719 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2535 113),Z6746,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3615,Z7616,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5006 u76 76),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2016,Z6050,Z2016,Z2016⟩,⟨Z2888,Z6969,Z2888,Z2888⟩⟩,⟨⟨Z349,(R Z4374 u90 90),Z349,Z349⟩,⟨(R u18 Z1296 18),Z5292,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2147 44),(R Z6364 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3212,Z7130,Z3212,Z3212⟩⟩,⟨⟨(R u44 Z580 44),Z4680,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1507,(R (R Z5553 u90 90) u102 102),Z1507,Z1507⟩,⟨(R Z2370 u14 14),Z6595,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3397,(R (R Z7519 u88 88) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),Z4855,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5747,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2598 49),(R Z6796 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3680,(R Z7670 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4066 u76 76) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5036 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2039,(R Z6114 u88 88),Z2039,Z2039⟩,⟨(R u113 Z2955 113),Z6994,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z392,Z4458,Z392,Z392⟩,⟨Z1376,(R Z5424 u90 90),Z1376,Z1376⟩,⟨Z2229,Z6420,Z2229,Z2229⟩,⟨(R u127 Z3249 127),(R Z7309 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4738 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5578 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6644 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3495,(R Z7544 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4888,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1879,(R Z5806 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2731 113),Z6820,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3741,Z7710,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28078 ok28078)
