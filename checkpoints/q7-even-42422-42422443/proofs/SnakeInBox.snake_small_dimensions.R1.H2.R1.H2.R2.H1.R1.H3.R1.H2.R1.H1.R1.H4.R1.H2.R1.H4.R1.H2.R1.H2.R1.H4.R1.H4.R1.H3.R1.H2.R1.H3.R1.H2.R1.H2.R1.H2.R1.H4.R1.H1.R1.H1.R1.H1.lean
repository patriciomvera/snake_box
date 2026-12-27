import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s33544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 882806691430072332) (lf 57349)) (node (lf 127005875364007) (lf 107214463991860) (lf 1062970470687408184) (lf 127005875364007)) (node (lf 180326886875206) (lf 98962489376808) (lf 180326886875206) (lf 180326886875206)) (node (lf 16175177963) (lf 14966882324) (lf 16175177963) (lf 16175177963))) (node (node (lf 79791760605864921497911300) (lf 3162451) (lf 120958627545108) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 109964249792584) (lf 9003074085033454960744) (lf 1466419)) (node (lf 50033483997203) (lf 837765193840148526) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867123) (lf 107764085415986) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 3441021) (lf 9002839860469435924516) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 95663149137936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 8855301946572114755638) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056315) (lf 1062977068226936936) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 1134996726765027356) (lf 9002902911963730853926) (lf 121506840682637)) (node (lf 68723839311925) (lf 810733700471226396) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257863) (lf 963883576398102606) (lf 15638257863) (lf 15638257863)) (node (lf 8658067577) (lf 990893082218528776) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335431) (lf 3162419) (lf 9002902897670079692812) (lf 1335431)) (node (lf 57727112224777) (lf 107214598209590) (lf 1098993765584617532) (lf 57727112224777)) (node (lf 13490495625) (lf 981886979388424232) (lf 13490495625) (lf 13490495625)) (node (lf 16175194319) (lf 129755190755348) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3490139) (lf 909835981346619412) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 138551552344148) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 186924762046546) (lf 9150666020136072118318) (lf 186924762046546) (lf 186924762046546)) (node (lf 139104664461493) (lf 122609103093820) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 13086556176) (lf 990900780679086116) (lf 5838921751)) (node (lf 35737953558581) (lf 864793387331960848) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 9298023806540972556346) (lf 942181) (lf 942181)) (node (lf 16846250171) (lf 8559919828922833928200) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 105564055535656) (lf 945863685296504874) (lf 1564833)) (node (lf 1581121) (lf 837755298235498524) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 1135043453861691488) (lf 66528037642281) (lf 66528037642281)) (node (lf 1157563659344281792) (lf 1098986070345678856) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11074084997) (lf 3178813) (lf 90163980304404) (lf 11074084997)) (node (lf 12550758539) (lf 981891933633462330) (lf 1098989372907094090) (lf 12550758539)) (node (lf 1053962173398212802) (lf 1117002666804314152) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107241) (lf 1062954526426628132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246859) (lf 3178857) (lf 1099008059235991572) (lf 10537246859)) (node (lf 33538930286613) (lf 138551552344160) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711868617) (lf 9150422829054728552500) (lf 16711868617) (lf 16711868617)) (node (lf 16712130743) (lf 127556503011423) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808402568) (lf 119857706909712) (lf 765703200144965670) (lf 101165808402568)) (node (lf 16711622839) (lf 138546787287056) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 9150485886046581620800) (lf 1925283) (lf 1925283)) (node (lf 141304224719069) (lf 6272631650169745866760) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830161) (lf 136350381572136) (lf 1044942877635706930) (lf 6509830161)) (node (lf 1614019) (lf 927827291588378652) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 120955406639112) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293449) (lf 738667307118788620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 1044928579017981972) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 105564055797824) (lf 9003056051943247773766) (lf 11142328850567594852390)) (node (lf 16040714439) (lf 1117024657037197352) (lf 16040714439) (lf 16040714439)) (node (lf 7986896979) (lf 891817740720455718) (lf 7986896979) (lf 7986896979))) (node (node (lf 18143082815497) (lf 3277173) (lf 801730897652367396) (lf 18143082815497)) (node (lf 101167217918116) (lf 95660598951952) (lf 101167217918116) (lf 101167217918116)) (node (lf 121510733373595) (lf 98962489638964) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 1098987173548294214) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 8560118003799113007142) (lf 14698111115)) (node (lf 102816351084699) (lf 1080949679992406044) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 1080969471202164800) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 990883186613731336) (lf 2105595) (lf 2105595))) (node (node (lf 55528894308389) (lf 963877534318641198) (lf 107764488044600) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 864786790262095912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 122608700981260) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 7748371178268217606156) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3424553) (lf 945832893065166860) (lf 548869)) (node (lf 1035927981531652258) (lf 107214464090164) (lf 111063828348988) (lf 1035927981531652258)) (node (lf 13490512069) (lf 837769590141796392) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 111055640977428) (lf 16980517101) (lf 16980517101))) (node (node (lf 13490004103) (lf 3342675) (lf 108856349261844) (lf 13490004103)) (node (lf 92487031319406406334308386) (lf 981897981551394894) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102157552558725185994768402) (lf 864786792409727022) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305913909) (lf 1004411580500721714) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190509587) (lf 3383707) (lf 120957285400612) (lf 46731190509587)) (node (lf 135802102669491) (lf 1116988373152940048) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 9298059833138968330294) (lf 778327) (lf 778327)) (node (lf 8389615675) (lf 1099008064269221996) (lf 8389615675) (lf 8389615675))) (node (node (lf 120956816408716) (lf 95662008287272) (lf 8560235097389424853030) (lf 120956816408716)) (node (lf 11658900736126696767540) (lf 8855247889082935050268) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16577781959) (lf 1080983764853276756) (lf 16577781959) (lf 16577781959)) (node (lf 8658034801) (lf 107761266819080) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3309875) (lf 990907376138338316) (lf 1597579)) (node (lf 10920940896786378440712) (lf 107214598307894) (lf 1099005860212703292) (lf 10920940896786378440712)) (node (lf 15638012041) (lf 1135009369000722472) (lf 15638012041) (lf 15638012041)) (node (lf 16040911055) (lf 1004393987374891044) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3408225) (lf 1098987168514752532) (lf 11476885643)) (node (lf 1482805) (lf 1080981571400237142) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 819754093865517108) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117027414004498612) (lf 108864806051910) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1499287) (lf 107214463729680) (lf 8560199067492894195748) (lf 1499287)) (node (lf 66524816023607) (lf 927847081589604368) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 102261024522298) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727732019261) (lf 765686706262409224) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1564827) (lf 113262784528424) (lf 1098986072627380266) (lf 1564827)) (node (lf 11806492703664705601592) (lf 9297996768450533867548) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807456308923179341512744) (lf 122604673466376) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3219847) (lf 9002902895471056437256) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3326269) (lf 120957285203988) (lf 13221798021)) (node (lf 1400973) (lf 1080971125435793466) (lf 127558114377832) (lf 1400973)) (node (lf 8634058124478159274122) (lf 6443139112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 1099000915631702052) (lf 1974511) (lf 1974511))) (node (node (lf 1140973579) (lf 3342697) (lf 747687702123823140) (lf 1140973579)) (node (lf 64325255864341) (lf 1135039060579942512) (lf 64325255864341) (lf 64325255864341)) (node (lf 16644751560) (lf 864790090139303988) (lf 16644751560) (lf 16644751560)) (node (lf 16577781943) (lf 129757338959980) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 131952334995472) (lf 8560054953404329705510) (lf 6107144219)) (node (lf 16711688377) (lf 138546787385360) (lf 16711688377) (lf 16711688377)) (node (lf 8929278100447367282850) (lf 963875879145603136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606975724) (lf 882795696045195272) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1581217) (lf 138551552344104) (lf 7748524321546269409330) (lf 1581217)) (node (lf 125907571875973) (lf 1080949679992766492) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 1062924286098661384) (lf 7449976939) (lf 7449976939)) (node (lf 3375377) (lf 76969840640012) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 107764085309460) (lf 11208417415)) (node (lf 11745452175) (lf 1116998268757737507) (lf 8707809069770579001418) (lf 11745452175)) (node (lf 16174932169) (lf 7084360467899201519662) (lf 16174932169) (lf 16174932169)) (node (lf 7718199347) (lf 120959098208294) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784712) (lf 3375481) (lf 7748434241857140441124) (lf 1224996691971784712)) (node (lf 134152768102564) (lf 105557411561488) (lf 134152768102564) (lf 134152768102564)) (node (lf 138003407855771) (lf 1080962874132398132) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130793) (lf 120959835824202) (lf 16712130793) (lf 16712130793))) (node (node (lf 15944730714125) (lf 864776894858919964) (lf 120957419618342) (lf 15944730714125)) (node (lf 855786745484361882) (lf 6862972507520915324956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547813) (lf 9298239982621621616704) (lf 16443547813) (lf 16443547813)) (node (lf 2105535) (lf 882798994580127752) (lf 2105535) (lf 2105535))) (node (node (lf 88255274414891845003001860) (lf 107214061436974) (lf 891820490707484728) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 981880382318559272) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 1044912086343999500) (lf 15772246187) (lf 15772246187)) (node (lf 3522845) (lf 6272640659568023879692) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 945863683283238924) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1116999922052169780) (lf 129755526299708) (lf 31338833174565)) (node (lf 15638012103) (lf 100062001020968) (lf 15638012103) (lf 15638012103)) (node (lf 7584211051) (lf 115455096930324) (lf 7584211051) (lf 7584211051))) (node (node (lf 1006739467) (lf 3359063) (lf 129749620326420) (lf 1006739467)) (node (lf 102816619602099) (lf 1080977173353726030) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953375891) (lf 963865983540953134) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 107764488331320) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182836931262867980292) (lf 3506559) (lf 891820489365307428) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 98961684070416) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 963870382258569270) (lf 1827023) (lf 1827023)) (node (lf 8255135803) (lf 6124949611188743929864) (lf 8255135803) (lf 8255135803))) (node (node (lf 270351) (lf 98960543219752) (lf 9003056034351061729318) (lf 270351)) (node (lf 532543) (lf 7084369465202851627036) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 1117024657037197396) (lf 1908841) (lf 1908841)) (node (lf 8657969217) (lf 1044909887320457224) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1044956069225103372) (lf 1089541)) (node (lf 58827831894059) (lf 1135007172595253302) (lf 120959568216134) (lf 58827831894059)) (node (lf 5302214667) (lf 963875879145439272) (lf 5302214667) (lf 5302214667)) (node (lf 1974385) (lf 107764958658596) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3514795) (lf 1062960569982205972) (lf 1155085)) (node (lf 64325255864371) (lf 119859854442586) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 7084387492795500675124) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 111063828521034) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 107214866432016) (lf 8707809048879858073636) (lf 14429905047)) (node (lf 66524279119913) (lf 105559559241744) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 1116994970223116346) (lf 1876163) (lf 1876163)) (node (lf 14020102025499227619388) (lf 107761266491400) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1826967) (lf 119859854393384) (lf 107764085391410) (lf 1826967)) (node (lf 12953526433) (lf 7896071240443822080028) (lf 12953526433) (lf 12953526433)) (node (lf 132506789404873) (lf 122604673794056) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293443) (lf 8560235080896750436360) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 801731996492808212) (lf 1543577607)) (node (lf 1351821) (lf 900827140743299136) (lf 1099005865581510760) (lf 1351821)) (node (lf 182526178574348) (lf 117654187327528) (lf 182526178574348) (lf 182526178574348)) (node (lf 1974509) (lf 1004400584578973734) (lf 1974509) (lf 1974509))) (node (node (lf 5301985295) (lf 3285391) (lf 7748380198661611896868) (lf 5301985295)) (node (lf 64324987297813) (lf 783712100156669968) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765696389844703002698) (lf 8855301945472603127860) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 66528440393833) (lf 909835982755938374) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107389979) (lf 138549404860432) (lf 882803394639970342) (lf 6107389979)) (node (lf 33539064487963) (lf 837755296490520604) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258149) (lf 1116998268757901376) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609204256988) (lf 8560027915313891016712) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 352291) (lf 878301994572759086) (lf 8560199075189475590194) (lf 352291)) (node (lf 1026930679425286276) (lf 981870487116922908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960523) (lf 1099000913752653832) (lf 7449960523) (lf 7449960523)) (node (lf 3490065) (lf 945832893064839180) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1044932977064558612) (lf 1122313)) (node (lf 16040452239) (lf 1135012667535654947) (lf 9003074068540780544074) (lf 16040452239)) (node (lf 1966286) (lf 9150395804158429397038) (lf 1966286) (lf 1966286)) (node (lf 16443662515) (lf 1099000915765919782) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 3473785) (lf 9002812838871671652388) (lf 5570207763)) (node (lf 31339772698647) (lf 117653515862032) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 9298239976024551850036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 1098989367538212938) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537050976269) (lf 963877533110681628) (lf 909834888009039910) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 8855220867485170778140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 109957605916744) (lf 7449944167) (lf 7449944167)) (node (lf 2056383) (lf 7748434226463977652232) (lf 2056383) (lf 2056383))) (node (node (lf 15369281669) (lf 1135002774548742190) (lf 1044942878038360120) (lf 15369281669)) (node (lf 118211393151111) (lf 1135002771930857512) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194667) (lf 105014366601236) (lf 7584194667) (lf 7584194667)) (node (lf 3522847) (lf 882796795825274892) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 1098986070614114316) (lf 1335429)) (node (lf 57728185999399) (lf 864791194952532022) (lf 945866977925742652) (lf 57728185999399)) (node (lf 1646789) (lf 864793387331960872) (lf 1646789) (lf 1646789)) (node (lf 7449960495) (lf 127556167467028) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885902347) (lf 3490135) (lf 14765555732) (lf 2885902347)) (node (lf 102816619585683) (lf 119859854393428) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089988771729391762) (lf 1135002771931168814) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664576181) (lf 13154902076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 13086916643) (lf 1044942876696182820) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1135006070465789968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922144) (lf 864793388674187322) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980598971) (lf 882782501905465352) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 107214597963816) (lf 107763548520490) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 9150404801462079504412) (lf 1581247) (lf 1581247)) (node (lf 66527500754985) (lf 1080981565830070358) (lf 66527500754985) (lf 66527500754985)) (node (lf 17249050817) (lf 945863683014803464) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 9003074034455920082956) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 900827140340645946) (lf 945866985576218698) (lf 10994736881380117200906)) (node (lf 99740291233317385788735498) (lf 1116998268757737512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171752) (lf 909817291058266148) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944059559941) (lf 3228003) (lf 127558113624084) (lf 15944059559941)) (node (lf 29140480991253) (lf 1135026965952036954) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 7896044232040197341236) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 14765555903) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 107215269134352) (lf 9003056033251550101540) (lf 12416458889)) (node (lf 12416639157) (lf 109957605818384) (lf 12416639157) (lf 12416639157)) (node (lf 1892547) (lf 900825484228100160) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 1044909887320129544) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 13087014952) (lf 891820490304831538) (lf 2214830097)) (node (lf 1597507) (lf 9298023790048298139676) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 1004411577682149384) (lf 136904835899593) (lf 136904835899593)) (node (lf 3383707) (lf 1098999264485212168) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 120957419438100) (lf 4764917767)) (node (lf 129753781928076) (lf 963875884313002048) (lf 9002956972751445442630) (lf 129753781928076)) (node (lf 12322920488879339913230) (lf 1117012562409111592) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 122606687060006) (lf 2105585) (lf 2105585))) (node (node (lf 13892706439) (lf 3482023) (lf 9002758795676143108132) (lf 13892706439)) (node (lf 101716973740197) (lf 85767544340496) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825607806998102042) (lf 9150485879449511854132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 113643749955258445950943288) (lf 122610312069190) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698127515) (lf 783715955829489692) (lf 8707664934791293583398) (lf 14698127515)) (node (lf 67623924949035) (lf 85767544438812) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906709733) (lf 9150548936441364922432) (lf 15906709733) (lf 15906709733)) (node (lf 1007735) (lf 6789149491433807593480) (lf 1007735) (lf 1007735))) (node (node (lf 1400995) (lf 878307492130979886) (lf 8707809056576439468082) (lf 1400995)) (node (lf 56630687899719) (lf 9298275991627431346204) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181262891) (lf 860278797688422412) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 1098955282677137420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133315338245) (lf 3408207) (lf 107764488011796) (lf 40133315338245)) (node (lf 1974447) (lf 109956800512035) (lf 9003074072938827055186) (lf 1974447)) (node (lf 50033618231379) (lf 819750796135940142) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 122608701227050) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 3219847) (lf 7453313358275015016484) (lf 5570256915)) (node (lf 65424633258007) (lf 136347495235600) (lf 65424633258007) (lf 65424633258007)) (node (lf 16913244378) (lf 7379562420672666271798) (lf 16913244378) (lf 16913244378)) (node (lf 17249018089) (lf 1062964968028889170) (lf 17249018089) (lf 17249018089))) (node (node (lf 10478020867438799962124) (lf 107212853477404) (lf 1062957275339915302) (lf 10478020867438799962124)) (node (lf 33539064504349) (lf 6862999529118679597084) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986798631) (lf 981894676372734024) (lf 7986798631) (lf 7986798631)) (node (lf 1958111) (lf 828737102253850632) (lf 1958111) (lf 1958111))) (node (node (lf 30239724199943) (lf 878304193998700596) (lf 9002902921859335503928) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 900818886352863272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 122607894986772) (lf 8389533805) (lf 8389533805)) (node (lf 3260709) (lf 9002758782482003574796) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8560117989505461846028) (lf 90117)) (node (lf 127005338427527) (lf 981883685752750132) (lf 1098999267706437688) (lf 127005338427527)) (node (lf 180324806475784) (lf 1080962874132037672) (lf 180324806475784) (lf 180324806475784)) (node (lf 16980484331) (lf 108856349286420) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740205152082650513412) (lf 3195219) (lf 1062950674377408532) (lf 9740205152082650513412)) (node (lf 32439284441139) (lf 1117002671837872200) (lf 32439284441139) (lf 32439284441139)) (node (lf 63227757748243) (lf 837765194645454894) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306159701) (lf 107764958773298) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161240211) (lf 3506557) (lf 107763145867300) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 963865983540641808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16913244316) (lf 9150449851752004452406) (lf 16913244316) (lf 16913244316)) (node (lf 8389615731) (lf 1062977062656868447) (lf 8389615731) (lf 8389615731))) (node (node (lf 87971467575436) (lf 1135014318951071772) (lf 7748542329347709157414) (lf 87971467575436)) (node (lf 68723839311901) (lf 7896017197248293535772) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 981897974907617358) (lf 15638257831) (lf 15638257831)) (node (lf 8658067569) (lf 8560117987306438590472) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3195187) (lf 7748542315054057996300) (lf 1597575)) (node (lf 57728185999369) (lf 981884785264377910) (lf 127558113624124) (lf 57728185999369)) (node (lf 1908937) (lf 102261024309288) (lf 1908937) (lf 1908937)) (node (lf 16175194287) (lf 129749620613140) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3539291) (lf 120959567183892) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 981902377450422358) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1531287650685304852) (lf 9298276001523035996206) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1135043461982863588) (lf 122609640030268) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10256777044238822162438) (lf 95668450738192) (lf 8707755005684329529380) (lf 10256777044238822162438)) (node (lf 31339772813353) (lf 1116994970222805008) (lf 31339772813353) (lf 31339772813353)) (node (lf 876647) (lf 900822186498523194) (lf 876647) (lf 876647)) (node (lf 16846119099) (lf 9002641686692668473352) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826977) (lf 105557613084712) (lf 120959433785386) (lf 1826977)) (node (lf 35738222010401) (lf 837755299040804892) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129453998121) (lf 13154902111) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162371) (lf 7453376393276635529224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3244349) (lf 107763145670676) (lf 13221568645)) (node (lf 15772115115) (lf 102265520914490) (lf 120960373522514) (lf 15772115115)) (node (lf 981897982089117834) (lf 1135017065582231592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 1062939679261450276) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537246853) (lf 3211625) (lf 6272640672762163413028) (lf 10537246853)) (node (lf 64325524332597) (lf 1117024659922944112) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761481) (lf 9297996781644673400884) (lf 1761481) (lf 1761481)) (node (lf 16577880279) (lf 127558315704424) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 119859854393360) (lf 882798996593393702) (lf 1269787)) (node (lf 12953526453) (lf 117654187327504) (lf 12953526453) (lf 12953526453)) (node (lf 1990851) (lf 9298059838636526469184) (lf 1990851) (lf 1990851)) (node (lf 141304224653533) (lf 6567779555349635563528) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6510092321) (lf 136347495456808) (lf 1062957276145221682) (lf 6510092321)) (node (lf 1630403) (lf 9150512887853136592924) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465800) (lf 1044940126038065160) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326217) (lf 747674506507747340) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 1062942977795899412) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 107215269396544) (lf 9003074066341757288518) (lf 11142328850567594852366)) (node (lf 13893165199) (lf 1135039055815114792) (lf 13893165199) (lf 13893165199)) (node (lf 7986896947) (lf 1004411579695415334) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 882803394505752612) (lf 10035172900632860393480)) (node (lf 1098979476296319140) (lf 98959536488464) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138003542139035) (lf 1080962874132299828) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 1098987168514957382) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698373275) (lf 878304192388087836) (lf 9002839861568947552294) (lf 14698373275)) (node (lf 138001260109995) (lf 1116978477548240924) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 1116998268757999680) (lf 15906676933) (lf 15906676933)) (node (lf 2105591) (lf 8560036922513145774088) (lf 2105591) (lf 2105591))) (node (node (lf 10773132748219717271556) (lf 981880387217866798) (lf 120958627577912) (lf 10773132748219717271556)) (node (lf 98531217821732469624815622) (lf 900815587817930792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 891789698409218060) (lf 16040943787) (lf 16040943787)) (node (lf 3440925) (lf 8560027917512914272268) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 90119) (lf 3522857) (lf 1098955282677465100) (lf 90119)) (node (lf 1035923583015338118) (lf 1080962877555081268) (lf 115461874925628) (lf 1035923583015338118)) (node (lf 13490512069) (lf 864791188308672552) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 111063492804628) (lf 16980484325) (lf 16980484325))) (node (node (lf 13490004101) (lf 3391829) (lf 111055640952852) (lf 13490004101)) (node (lf 92487031301390908245950482) (lf 113256140750883) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 9150449847353957941294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329169461) (lf 1062954527366152242) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801122323) (lf 3408255) (lf 1044925280483246116) (lf 46732801122323)) (node (lf 101717107859607) (lf 1135002771930857488) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 100062001266742) (lf 778319) (lf 778319)) (node (lf 8255332443) (lf 1099008059235991647) (lf 8255332443) (lf 8255332443))) (node (node (lf 120957017759884) (lf 107214061027368) (lf 8707809049979369701414) (lf 120957017759884)) (node (lf 11658900734477227950108) (lf 9150395794262824747036) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781927) (lf 131948912312404) (lf 16577781927) (lf 16577781927)) (node (lf 8658034785) (lf 909801896486076424) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 3326259) (lf 8560235083095773691916) (lf 1335443)) (node (lf 10920940896786378424328) (lf 1080963977066709046) (lf 1099008059235991612) (lf 10920940896786378424328)) (node (lf 1663051) (lf 900825483422728232) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1004400584444756004) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3440993) (lf 945866977925742612) (lf 13624369291)) (node (lf 33538930286643) (lf 1135024766928781398) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 819754094670823476) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513980596) (lf 108864805265478) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1761431) (lf 100066497314832) (lf 8707773020082839044132) (lf 1761431)) (node (lf 66524279136297) (lf 105558753935376) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 1080966172667183162) (lf 1892581) (lf 1892581)) (node (lf 70926889558077) (lf 801715503818244104) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1826971) (lf 13086916648) (lf 828760191998033970) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 7379562406379015110684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751456828358694338600) (lf 1004392885984198664) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227907) (lf 8560199052099731406856) (lf 3227907) (lf 3227907)))) (node (node (node (lf 882795696314450053) (lf 3350935) (lf 1044925280483049492) (lf 882795696314450053)) (node (lf 1941675) (lf 1116994973108994106) (lf 129757137633388) (lf 1941675)) (node (lf 7315480589) (lf 131948912214056) (lf 7315480589) (lf 7315480589)) (node (lf 16175177961) (lf 860280998456541222) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973575) (lf 3178861) (lf 882796797435887652) (lf 1140973575)) (node (lf 33538661720085) (lf 1135043456478969976) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 7896071253637961613364) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 134153573490804) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 131954482479120) (lf 8707628905994274553894) (lf 3959644179)) (node (lf 1116998273120780468) (lf 783712100156768284) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876069) (lf 981890277923520576) (lf 1876069) (lf 1876069)) (node (lf 1153060609606975708) (lf 7453223270889304653832) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1335331) (lf 810743601377476654) (lf 990900781618610226) (lf 1335331)) (node (lf 125357748953282) (lf 1116978477548601372) (lf 125357748953282) (lf 125357748953282)) (node (lf 8255283307) (lf 1098953083654234120) (lf 8255283307) (lf 8255283307)) (node (lf 3408145) (lf 107761534926860) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 891810587452260372) (lf 13355901063)) (node (lf 16040452267) (lf 1116998271643877440) (lf 9002956974950468698186) (lf 16040452267)) (node (lf 16107815112) (lf 810743596075876398) (lf 16107815112) (lf 16107815112)) (node (lf 16577896691) (lf 1044940128051331110) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971768328) (lf 3408249) (lf 990889785562644516) (lf 1224996691971768328)) (node (lf 1499191) (lf 109955994943504) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 1116991671688233012) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130745) (lf 1044946177043005514) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888187405) (lf 878307490923020316) (lf 1044926379994873894) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 7084333436405832597532) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369543845) (lf 9298276011418640646208) (lf 15369543845) (lf 15369543845)) (node (lf 2056439) (lf 8560054936911655288840) (lf 2056439) (lf 2056439))) (node (node (lf 10773348927598900822020) (lf 1080959579020197934) (lf 909834889216999480) (lf 10773348927598900822020)) (node (lf 113812943986823) (lf 95663954444328) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 1044957718492545036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359007) (lf 6567788564747913576460) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 120959433539596) (lf 1106053)) (node (lf 22542605918217) (lf 1135014320561684532) (lf 134153572876348) (lf 22542605918217)) (node (lf 13490512009) (lf 1080963973643681832) (lf 13490512009) (lf 13490512009)) (node (lf 7584211047) (lf 14764728340) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 3408215) (lf 134148203708436) (lf 1812045835)) (node (lf 100617462112403) (lf 1117005970372755534) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605361344659) (lf 95663954755630) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676543674628493180980) (lf 122608701341752) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 909834887874822180) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 98962489376784) (lf 135801968418967) (lf 135801968418967)) (node (lf 193522637217886) (lf 1116992771199860790) (lf 193522637217886) (lf 193522637217886)) (node (lf 16980599027) (lf 6272523563778688778248) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 107214463729704) (lf 882803394908405802) (lf 221207)) (node (lf 516155) (lf 7379517370382741323804) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 1135039055815114836) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657838145) (lf 1062924286098374664) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3473719) (lf 1098999264753647628) (lf 872488965)) (node (lf 10994520702000933650442) (lf 1135014320695902262) (lf 1044943978355294278) (lf 10994520702000933650442)) (node (lf 7181393995) (lf 981890277923356712) (lf 7181393995) (lf 7181393995)) (node (lf 62129856946281) (lf 107763146154020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3539297) (lf 1098989367538040852) (lf 15944059559947)) (node (lf 33538661834789) (lf 1080983770423492698) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248573974) (lf 7379535397975390371892) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 115461875818578) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376969) (lf 105557411520528) (lf 1044956070835716132) (lf 12416376969)) (node (lf 66524816023593) (lf 1080969471201902608) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 1135009369001033786) (lf 1876131) (lf 1876131)) (node (lf 14020102025499227553852) (lf 891787497707831304) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1564815) (lf 6442778659) (lf 891810587452342322) (lf 1564815)) (node (lf 17248559289) (lf 864776896805077020) (lf 17248559289) (lf 17248559289)) (node (lf 136904835915977) (lf 107764958429192) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326211) (lf 8707809033486695284744) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 91263491948564) (lf 2617319431)) (node (lf 1941669) (lf 927848738507571264) (lf 1099008064604766316) (lf 1941669)) (node (lf 22281027596) (lf 1080981565829988392) (lf 22281027596) (lf 22281027596)) (node (lf 17248952553) (lf 860288695038050342) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 3375473) (lf 990883188492779556) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 810733698323546128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765570287405265141786) (lf 9150449850652492824628) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 70926621122665) (lf 945864779774967878) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361555) (lf 89620666974236) (lf 7453286337776762372134) (lf 10537361555)) (node (lf 33539064422427) (lf 864776894657396764) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852630117) (lf 1135012667535818816) (lf 7852630117) (lf 7852630117)) (node (lf 1056891) (lf 8707601867903835865096) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 837765199141748782) (lf 9002920932959310135346) (lf 417827)) (node (lf 125357547602052) (lf 1080949679992864796) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960491) (lf 76972189450252) (lf 7449960491) (lf 7449960491)) (node (lf 3522833) (lf 120955674460172) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293831) (lf 3457357) (lf 1062947375842476052) (lf 22541129293831)) (node (lf 96218744414351) (lf 1135012670153392192) (lf 1044956073922723922) (lf 96218744414351)) (node (lf 16107815112) (lf 9297969756748374245422) (lf 16107815112) (lf 16107815112)) (node (lf 16577880275) (lf 122606955495466) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 3506553) (lf 828752495416639524) (lf 3422740499)) (node (lf 65424767508519) (lf 119852807553040) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 9298276004821570879540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114409) (lf 122610312167506) (lf 16712114409) (lf 16712114409))) (node (node (lf 85835946946058649289785356) (lf 981874339434151964) (lf 945863685028069414) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 9150368772665060474908) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986815079) (lf 1080973869248577608) (lf 7986815079) (lf 7986815079)) (node (lf 2023663) (lf 990889783683596296) (lf 2023663) (lf 2023663))) (node (node (lf 1026919682161262724) (lf 1135014320159031342) (lf 1062957276547874872) (lf 1026919682161262724)) (node (lf 8486466157489772093634) (lf 819754091852234792) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389501035) (lf 122606552645652) (lf 8389501035) (lf 8389501035)) (node (lf 3178789) (lf 7305658327697637818380) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 7748524300655548481548) (lf 1597573)) (node (lf 57727112241161) (lf 900827140072210486) (lf 1098989367538040892) (lf 57727112241161)) (node (lf 15638012101) (lf 900822184887795752) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 127550328922132) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3539287) (lf 127556503011348) (lf 5033517067)) (node (lf 133603213631667) (lf 13087014996) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970752647314) (lf 1080959575597514798) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028069) (lf 13154115644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175955) (lf 89620666875920) (lf 1062957275205697572) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 864791188308672528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585337444088922144) (lf 864793389479493690) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16846315739) (lf 7305541231908302716936) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 102265520603176) (lf 1044928579018129450) (lf 1319067)) (node (lf 1564859) (lf 9297978754052024352796) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 1117010363385905238) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018097) (lf 120959433506824) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 747687700647411732) (lf 2483134469)) (node (lf 12550791339) (lf 927848738104918074) (lf 120959836651594) (lf 12550791339)) (node (lf 129207314800843) (lf 1135012667535654952) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 945846088077295652) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140957189) (lf 3260771) (lf 129757136912404) (lf 1140957189)) (node (lf 64324987412517) (lf 131954482479200) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650887) (lf 8043618184630142189620) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 14765555807) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319049) (lf 113260637044752) (lf 9003074047650059616292) (lf 1319049)) (node (lf 136901614297269) (lf 113256140750864) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 7896107289032050409536) (lf 1892515) (lf 1892515)) (node (lf 139105067245789) (lf 1062924286098046984) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 131952334995496) (lf 909834888814346290) (lf 4362346525)) (node (lf 581699) (lf 900805693824106524) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 909801897895477256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178761) (lf 8707908112678497615880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 1044926379994693652) (lf 4765048839)) (node (lf 1433647) (lf 981890282822516800) (lf 1044956073117417542) (lf 1433647)) (node (lf 13893198023) (lf 131948912312360) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 107764958674982) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3506545) (lf 6789167521225479897124) (lf 13892968591)) (node (lf 134702591025331) (lf 85768349646864) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439179) (lf 9298059832039456702516) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 1062958376529264710) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627475) (lf 878297595318222876) (lf 9002812839971183280166) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 963856087935942684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 981890278326222912) (lf 16443580645) (lf 16443580645)) (node (lf 1007727) (lf 747672308961034248) (lf 1007727) (lf 1007727))) (node (node (lf 1466531) (lf 927848737299611694) (lf 1044956071775240242) (lf 1466531)) (node (lf 47833655336967) (lf 810743593928343592) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040960235) (lf 1004393985764278284) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 6125057699778824273932) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3457359) (lf 891813885987192852) (lf 40134926016521)) (node (lf 16174817455) (lf 109964249694280) (lf 1062977070173093992) (lf 16174817455)) (node (lf 63227757764691) (lf 8855256906177794457646) (lf 63227757764691) (lf 63227757764691)) (node (lf 16309182643) (lf 1004411579963850794) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 3375485) (lf 990893084097576996) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 138546786926608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832844956) (lf 864791189650931766) (lf 14832844956) (lf 14832844956)) (node (lf 17249018041) (lf 127558113624159) (lf 17249018041) (lf 17249018041))) (node (node (lf 10478020865789331144716) (lf 1080953531236483100) (lf 1098986072358944806) (lf 10478020865789331144716)) (node (lf 68723570860085) (lf 7084360458003596869660) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 1117002666804510792) (lf 6912794663) (lf 6912794663)) (node (lf 1958079) (lf 882806691161636872) (lf 1958079) (lf 1958079))) (node (node (lf 88859811084653856798556166) (lf 864790095440904244) (lf 9002920936257845018680) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 98961684070440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 14965768212) (lf 8389501029) (lf 8389501029)) (node (lf 3309861) (lf 882798994848563212) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8707691942095406694412) (lf 155653)) (node (lf 127005875298439) (lf 981891933230809140) (lf 9003056044246666379320) (lf 127005875298439)) (node (lf 1477237857281687560) (lf 1116991671687872552) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 139104396091621) (lf 108864469516308) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9740205152083120300038) (lf 3277139) (lf 1098979471933243412) (lf 9740205152083120300038)) (node (lf 63225878470707) (lf 113262784577614) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026183699) (lf 7379562416274619760686) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867093) (lf 107764085678130) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 3539325) (lf 891802890870947876) (lf 14161436819)) (node (lf 101717107957927) (lf 95663954444304) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 900819987475267638) (lf 794719) (lf 794719)) (node (lf 8389615723) (lf 1062977070374420584) (lf 8389615723) (lf 8389615723))) (node (node (lf 120957017759898) (lf 95660598951971) (lf 8707773021182350671910) (lf 120957017759898)) (node (lf 68723570810909) (lf 8043591149838238384156) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 1080981565829988436) (lf 16040911047) (lf 16040911047)) (node (lf 8658067553) (lf 8707691939896383438856) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3227955) (lf 8560199054298754662412) (lf 1204363)) (node (lf 10920940896786378440740) (lf 981891933365026870) (lf 134155183489084) (lf 10920940896786378440740)) (node (lf 1646729) (lf 1080966172666970152) (lf 1646729) (lf 1646729)) (node (lf 16040943823) (lf 134155384815636) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3318163) (lf 1044943972181000212) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 981902379597906006) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 186924762046484) (lf 6863008549512073887796) (lf 186924762046484) (lf 186924762046484)) (node (lf 9298276040563618513076) (lf 129757338239036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237139) (lf 107214061027344) (lf 9002902910864219226148) (lf 1237139)) (node (lf 66524279136309) (lf 1135009369000722448) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 9150485882748046737466) (lf 942183) (lf 942183)) (node (lf 9298289549712696230074) (lf 738665108095533064) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269911) (lf 107215269134376) (lf 1044942877098836010) (lf 1269911)) (node (lf 70922862567481) (lf 8855274910680699322396) (lf 70922862567481) (lf 70922862567481)) (node (lf 66527500509225) (lf 630578720997998600) (lf 66527500509225) (lf 66527500509225)) (node (lf 3187075) (lf 990900778800037896) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 891802890870751252) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 107214866743354) (lf 1044950575425060946) (lf 8633913991695749628042)) (node (lf 1053955576127045770) (lf 113256140750888) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194345) (lf 1098983323445657636) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771370446980) (lf 3228009) (lf 6567788577942053109796) (lf 85771370446980)) (node (lf 31339638464533) (lf 1117024662070427760) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040023) (lf 7379562419573154644020) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 129755526979692) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378259) (lf 10939531280) (lf 7453250308979743342630) (lf 1946378259)) (node (lf 136902151184565) (lf 119853210615824) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990819) (lf 927847082797678656) (lf 1990819) (lf 1990819)) (node (lf 139104664527069) (lf 6789140484234552836104) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319069) (lf 136352529055784) (lf 1098986073164251186) (lf 1319069)) (node (lf 1663171) (lf 981870486714220572) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449416) (lf 1044909887320743944) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244301) (lf 801717702841499660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 828760191729549332) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1080969474624847936) (lf 990907380299087946) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 1135043453861691432) (lf 16040714383) (lf 16040714383)) (node (lf 8255332435) (lf 945860936248999974) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224988445433233416) (lf 3342709) (lf 7305712384087305895972) (lf 1224988445433233416)) (node (lf 134152768102578) (lf 100059182333968) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407855819) (lf 1135006070466052148) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130805) (lf 1099000917913403462) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618171440365453450) (lf 864776894657355804) (lf 107763280085030) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 1134992876326158364) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676901) (lf 1135012667535917120) (lf 15906676901) (lf 15906676901)) (node (lf 2105583) (lf 8707610875103090622472) (lf 2105583) (lf 2105583))) (node (node (lf 10773348927599102173218) (lf 981891932828155950) (lf 1044936275599523896) (lf 10773348927599102173218)) (node (lf 98531217821735768159698950) (lf 927837185984806952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 1004411577950584844) (lf 16846250187) (lf 16846250187)) (node (lf 3473693) (lf 8707601870102859120652) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 891820487754694668) (lf 155655)) (node (lf 1035927981061849222) (lf 1080971125033140276) (lf 14765555772) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 900819985864507432) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135039063399416036) (lf 111057050353684) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 109960357789828) (lf 3424597) (lf 14764441620) (lf 109960357789828)) (node (lf 92487031319405306755432466) (lf 113256140750915) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020455122562727954) (lf 900815588623450158) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 122607895019576) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190509573) (lf 3441023) (lf 1062939679261163556) (lf 46731190509573)) (node (lf 135802102669479) (lf 837768490630152208) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 1080963973643927606) (lf 1827035) (lf 1827035)) (node (lf 8255332411) (lf 630578715964833800) (lf 8255332411) (lf 8255332411))) (node (node (lf 270363) (lf 98959536488483) (lf 1044956070969933862) (lf 270363)) (node (lf 11658900736126696718364) (lf 9297969746852769595420) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15503777959) (lf 136347495694420) (lf 15503777959) (lf 15503777959)) (node (lf 8658034753) (lf 945830694041911304) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3424565) (lf 8707809035685718540300) (lf 1597587)) (node (lf 1400875) (lf 1080971125167358006) (lf 909835989533933638) (lf 1400875)) (node (lf 6107553867) (lf 927847081589604392) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 1004403882979688484) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3473761) (lf 120959835652116) (lf 13624500363)) (node (lf 31339638579237) (lf 119853210615843) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672326) (lf 9150404814656219037748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135043461982748852) (lf 122608835657798) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12282159251) (lf 107214597963792) (lf 9002920925262728740900) (lf 12282159251)) (node (lf 35737953542185) (lf 963875879145439248) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925349) (lf 1135009369000935482) (lf 1925349) (lf 1925349)) (node (lf 68727329366077) (lf 828737101985120264) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237135) (lf 117660831105064) (lf 882806693980209202) (lf 1237135)) (node (lf 11806492703664705601568) (lf 7600923335263932383260) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807751488355205353373736) (lf 860278797419986952) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260675) (lf 9002920909869565952008) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1062939679260966932) (lf 1105927)) (node (lf 11476967565) (lf 1116999922454822970) (lf 134155184144500) (lf 11476967565)) (node (lf 22281027658) (lf 136347495596072) (lf 22281027658) (lf 22281027658)) (node (lf 16175177961) (lf 860285396503117862) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154255887) (lf 3244397) (lf 7305658340891777351716) (lf 3154255887)) (node (lf 64325524299813) (lf 1135043458626453624) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626072694859) (lf 8043645206227906461748) (lf 67626072694859) (lf 67626072694859)) (node (lf 9150697582724241866934) (lf 134153572876383) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644171) (lf 136350381572112) (lf 6789203551122010554406) (lf 3959644171)) (node (lf 1531963) (lf 810733698323644444) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 105559559405632) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609606910172) (lf 7748371176069194350600) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 303139) (lf 878300895061114926) (lf 9002902918560800620594) (lf 303139)) (node (lf 109964384813188) (lf 1134992876326518812) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315742795) (lf 1098983321566609416) (lf 7315742795) (lf 7315742795)) (node (lf 3440913) (lf 891789696731086860) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 909824986230177812) (lf 13356032135)) (node (lf 11745419407) (lf 1116998268757762112) (lf 1044956073385853002) (lf 11745419407)) (node (lf 1687752) (lf 810743596881182766) (lf 1687752) (lf 1687752)) (node (lf 16846332147) (lf 1062954526560845862) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3424633) (lf 8560090981101837107236) (lf 1204243)) (node (lf 31339772796967) (lf 113254932480016) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1135006070466150452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 1044946171204460618) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537319477269) (lf 900827138327379996) (lf 1098969576328626214) (lf 33537319477269)) (node (lf 1126004372998078618) (lf 783712102706954268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074085041038983332) (lf 7896134315027861192776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2056431) (lf 882803392626704392) (lf 2056431) (lf 2056431))) (node (node (lf 12148056197) (lf 1116988376039227438) (lf 945863686236028984) (lf 12148056197)) (node (lf 118210990497927) (lf 1080959575597105192) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 1062954524816015372) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 6789149493632830849036) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1044942875085570060) (lf 1138821)) (node (lf 57727112241189) (lf 837769597188259894) (lf 1044943972181000252) (lf 57727112241189)) (node (lf 15638012103) (lf 1116992771199516712) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 14967078932) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3424599) (lf 108864805060628) (lf 2885787659)) (node (lf 133602945179827) (lf 1135020368882270286) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954113218) (lf 1080959575597416494) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 1004411580903374904) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645083369476) (lf 13086556195) (lf 945863684893851684) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 1080962874132037648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818464) (lf 9298276005921082507318) (lf 193520556818464) (lf 193520556818464)) (node (lf 16980599019) (lf 6789032397843495747592) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 100059182333987) (lf 882806693443338282) (lf 221199)) (node (lf 516151) (lf 819740899725983772) (lf 516151) (lf 516151)) (node (lf 62129454243913) (lf 1135043453861691476) (lf 62129454243913) (lf 62129454243913)) (node (lf 17249050873) (lf 1098953083654209544) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 8707908114877520871436) (lf 1409359877)) (node (lf 10994736881380318601250) (lf 864793393975787578) (lf 1062958376864809030) (lf 10994736881380318601250)) (node (lf 6107521035) (lf 105559559241768) (lf 6107521035) (lf 6107521035)) (node (lf 70926084186217) (lf 122608701177892) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140957195) (lf 3162467) (lf 1044950569250865172) (lf 1140957195)) (node (lf 33538661834773) (lf 1117012567442522202) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134471) (lf 7600896326860307644468) (lf 14430134471) (lf 14430134471)) (node (lf 7986896951) (lf 115461875032146) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237129) (lf 105564055535632) (lf 1098999266364260388) (lf 1237129)) (node (lf 11511308765289750364200) (lf 1116998268757737488) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1925351) (lf 9298276008120105762874) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347516) (lf 909801896485748744) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140627507527822) (lf 10939531304) (lf 1044932977064640562) (lf 8191210140627507527822)) (node (lf 17248559265) (lf 8855301932278463594524) (lf 17248559265) (lf 17248559265)) (node (lf 136905372803301) (lf 107761267105800) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 9002956938666584981512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 107763279904788) (lf 4764803079)) (node (lf 1941645) (lf 105564055699520) (lf 8560235114981610897478) (lf 1941645)) (node (lf 1695823) (lf 119853210615848) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 1004403883113906214) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 3441009) (lf 8560036937906308562980) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 837755296490422288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696389844703002650) (lf 9298023803242437673012) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 66528306077753) (lf 1004418178912763974) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 85766403588124) (lf 990889785696862246) (lf 10537361547)) (node (lf 67624059232299) (lf 900805692213231644) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315693605) (lf 963875879816708160) (lf 7315693605) (lf 7315693605)) (node (lf 1056887) (lf 9002749773083725561864) (lf 1056887) (lf 1056887))) (node (node (lf 1351843) (lf 878304193596047406) (lf 990907378688475186) (lf 1351843)) (node (lf 1630279) (lf 1116978477548699676) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 122604941901836) (lf 8255266891) (lf 8255266891)) (node (lf 3178773) (lf 1044912086343385100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133315338247) (lf 3539277) (lf 1098976173398310932) (lf 40133315338247)) (node (lf 8781505959233624260750) (lf 1135012667535679552) (lf 1062970472432238674) (lf 8781505959233624260750)) (node (lf 1966280) (lf 6863008546213539004462) (lf 1966280) (lf 1966280)) (node (lf 16577880243) (lf 107764958707754) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570224147) (lf 3539321) (lf 882806693040685092) (lf 5570224147)) (node (lf 30239992635415) (lf 6442778640) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 7084387493895012302902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 1044950569250971730) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10477894764999764770828) (lf 981891931620196380) (lf 120959433752614) (lf 10477894764999764770828)) (node (lf 35738222026781) (lf 9297942725255005323292) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 8043744296414825070664) (lf 7047274567) (lf 7047274567)) (node (lf 2023647) (lf 8560090965708674318344) (lf 2023647) (lf 2023647))) (node (node (lf 1368103) (lf 819754099167117364) (lf 1098986073566904376) (lf 1368103)) (node (lf 7896134315035445444742) (lf 837768490630152232) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 105014500835348) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195173) (lf 7453232280287582666764) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 990900779068473356) (lf 1138823)) (node (lf 31338833158153) (lf 927841589735833654) (lf 1044950569250865212) (lf 31338833158153)) (node (lf 13490495625) (lf 102260219002920) (lf 13490495625) (lf 13490495625)) (node (lf 16175194347) (lf 127558314950676) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3359067) (lf 129755526299668) (lf 9597722763)) (node (lf 133603213598867) (lf 131954482479188) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 1116988373153349678) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 14966882364) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838659603) (lf 107212852920336) (lf 1098986072224727076) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 100062001020944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 8855301948771138011194) (lf 843877) (lf 843877)) (node (lf 16846315707) (lf 7748263089678137262088) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 107214866432040) (lf 891820489767960618) (lf 1319063)) (node (lf 1564855) (lf 7084387479601361141788) (lf 1564855) (lf 1564855)) (node (lf 66527500738633) (lf 1135024762163822678) (lf 66527500738633) (lf 66527500738633)) (node (lf 17249018049) (lf 1044942874817134600) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 801730896981164052) (lf 2483200005)) (node (lf 11745452171) (lf 107214866645050) (lf 1044946177378549834) (lf 11745452171)) (node (lf 120410416439435) (lf 109956800512040) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 1004418176631062564) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1946296333) (lf 3309923) (lf 1062977062656868372) (lf 1946296333)) (node (lf 64324987412501) (lf 136352529055840) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430036119) (lf 837768493180338228) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 14967079108) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515681) (lf 13086916624) (lf 6567806593440074252326) (lf 1515681)) (node (lf 12953526455) (lf 6443139088) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 8043681241621995257920) (lf 1990891) (lf 1990891)) (node (lf 139105067180253) (lf 1098953083653881864) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830173) (lf 131954482479144) (lf 945863685833375794) (lf 6509830173)) (node (lf 614467) (lf 9150485866255372320796) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 945830694914506760) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211529) (lf 9003056017858387312648) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 1062940778772611092) (lf 9597689991)) (node (lf 25841409253391) (lf 981891934036115520) (lf 1098999268645961798) (lf 25841409253391)) (node (lf 16040714443) (lf 136347495694376) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 107763280371750) (lf 7852679251) (lf 7852679251))) (node (node (lf 927837190347636870) (lf 3539313) (lf 8560054952304818077732) (lf 927837190347636870)) (node (lf 134702322573477) (lf 1116978477548142608) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003542139091) (lf 927840485727911988) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 1062958370959122502) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111123) (lf 878300893853155356) (lf 828753594928267302) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 981870486713860124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 8855419045659984740416) (lf 15638241477) (lf 15638241477)) (node (lf 974959) (lf 882796795556839432) (lf 974959) (lf 974959))) (node (node (lf 1351717) (lf 95668451049518) (lf 9003056040948131495986) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 819750793317302312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 107764958461964) (lf 16846266603) (lf 16846266603)) (node (lf 3326229) (lf 738667308729532428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061023700435124228) (lf 3490127) (lf 909828284765110292) (lf 9740061023700435124228)) (node (lf 1974465) (lf 109957605818403) (lf 1099005867192123496) (lf 1974465)) (node (lf 47834460741651) (lf 9297978763947629002798) (lf 47834460741651) (lf 47834460741651)) (node (lf 9224480056519836713138) (lf 1004403883919212594) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 3391869) (lf 8560118002699601379364) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 864786790262095888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944732) (lf 7896071254737473241142) (lf 138553297944732) (lf 138553297944732)) (node (lf 16712016057) (lf 127558315901032) (lf 16712016057) (lf 16712016057))) (node (node (lf 10478020867438799912972) (lf 1080971123422527516) (lf 7748524314949199642662) (lf 10478020867438799912972)) (node (lf 68723570860061) (lf 7379508363183486566428) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 1135017065582428232) (lf 16040927463) (lf 16040927463)) (node (lf 9445859000902036996286) (lf 7453313342881852227592) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88859811120682653817520134) (lf 878307492533633076) (lf 8560235107285029503032) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 963869282075574312) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408036) (lf 13154902036) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 882803392895139852) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 107761535254540) (lf 286725)) (node (lf 819750800901554310) (lf 98966986031156) (lf 108864805060668) (lf 819750800901554310)) (node (lf 180326886875144) (lf 1135006070465789992) (lf 180326886875144) (lf 180326886875144)) (node (lf 16175177957) (lf 108858027065364) (lf 16175177957) (lf 16175177957))) (node (node (lf 9740205152083120300036) (lf 3293523) (lf 13153828884) (lf 9740205152083120300036)) (node (lf 92484965266054652776169490) (lf 963883583041880142) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020456222141603906) (lf 864786791604420654) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 122608701292594) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 945853788618670227) (lf 3359103) (lf 945846087204700196) (lf 945853788618670227)) (node (lf 101717107957911) (lf 1080959575597105168) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 9150485880549023481910) (lf 778331) (lf 778331)) (node (lf 8389615707) (lf 1099005860212703327) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084556) (lf 95668450738216) (lf 9002920926362240368678) (lf 990879889489084556)) (node (lf 11658630518499585720348) (lf 810733701276532764) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040911015) (lf 119853210615892) (lf 16040911015) (lf 16040911015)) (node (lf 8658067521) (lf 9002839845076273135624) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3277107) (lf 9002920912068589207564) (lf 1335435)) (node (lf 10920940888539839889416) (lf 100066497658934) (lf 1062977062656868412) (lf 10920940888539839889416)) (node (lf 15638012041) (lf 1116994970222805032) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 860278799299035172) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3375457) (lf 1062958370958917652) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 117660831187030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 7084369478396991160372) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 134155384815676) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1237127) (lf 98966985670672) (lf 7748542328248197529636) (lf 1237127)) (node (lf 35737953558569) (lf 900825483422728208) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 9298059835337991585850) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 747672307484491784) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 109964249595944) (lf 1062957275608350762) (lf 1269903)) (node (lf 11806208975238779568160) (lf 9150422815860589019164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807751488355205487820840) (lf 105012487421960) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195139) (lf 8707754990291166740488) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3309885) (lf 909817289648668692) (lf 13221601413)) (node (lf 1400997) (lf 1080966176089964602) (lf 1062964973934575698) (lf 1400997)) (node (lf 1053962173196812426) (lf 1117005965339246632) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194345) (lf 1098968476817285156) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 3309929) (lf 6789149506826970382372) (lf 1171471)) (node (lf 64325255864357) (lf 1135039058432458864) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040009) (lf 7600923348458071916596) (lf 2040009) (lf 2040009)) (node (lf 16577781975) (lf 129755526299743) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 13087014928) (lf 990885387650285606) (lf 3959660571)) (node (lf 16711622837) (lf 136347495694352) (lf 16711622837) (lf 16711622837)) (node (lf 1597603) (lf 9150512907644345892928) (lf 1597603) (lf 1597603)) (node (lf 9445872513900345131228) (lf 738665109706276872) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12953329821) (lf 138549404860456) (lf 7453376416366379712562) (lf 12953329821)) (node (lf 1728707) (lf 85768350105628) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1062954524547579912) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 828739301008375820) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 97860561813524) (lf 13355835527)) (node (lf 11745452199) (lf 1080971125838446656) (lf 8560235117180634153034) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 6862999539014284247086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 1004418176765280294) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971784716) (lf 3252619) (lf 7453286336677250744356) (lf 1224996691971784716)) (node (lf 134152566751396) (lf 102258474024976) (lf 134152566751396) (lf 134152566751396)) (node (lf 120410684874907) (lf 963869282746941492) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 945866978798223434) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 864780749122306076) (lf 891803990382575654) (lf 1286173)) (node (lf 138001260044443) (lf 6641611578635998052380) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 9150666030031676768320) (lf 16443547845) (lf 16443547845)) (node (lf 2105567) (lf 9002758780282980319240) (lf 2105567) (lf 2105567))) (node (node (lf 10773348921001831055364) (lf 95668451147822) (lf 1098979471933276216) (lf 10773348921001831055364)) (node (lf 118211393167559) (lf 95663149137960) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 945832893937762316) (lf 16846250155) (lf 16846250155)) (node (lf 3490077) (lf 9002749775282748817420) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 909834886264209420) (lf 155659)) (node (lf 8486322024707295297670) (lf 1116991674574110772) (lf 127556503011388) (lf 8486322024707295297670)) (node (lf 1646791) (lf 100061195714600) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 122609103093780) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3490133) (lf 127550328635412) (lf 1138699)) (node (lf 92487031319406406267060242) (lf 113262784675918) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102158438020456222074355730) (lf 900815589428756526) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389300) (lf 107764958822456) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801187861) (lf 3473791) (lf 1098968476816998436) (lf 46732801187861)) (node (lf 135802102669463) (lf 864790088797028368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827031) (lf 1116992771199762486) (lf 1827031) (lf 1827031)) (node (lf 8255266907) (lf 6051162634893771505672) (lf 8255266907) (lf 8255266907))) (node (node (lf 270359) (lf 98966985670696) (lf 8707908129171172032550) (lf 270359)) (node (lf 1564735) (lf 6863008536317934354460) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 138546787385428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657969249) (lf 120955406352392) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 9002956940865608237068) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 1116992774085738550) (lf 945864786552963142) (lf 32438747488267)) (node (lf 7181295691) (lf 105558753935400) (lf 7181295691) (lf 7181295691)) (node (lf 8855513644349823500462) (lf 122606552842276) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 1044946171204288532) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 119857706958938) (lf 31339638579221) (lf 31339638579221)) (node (lf 12617996332616565440534) (lf 9297978767246163886132) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 111063829307466) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 102265520603152) (lf 8560235096289913225252) (lf 12282159239)) (node (lf 66524816023605) (lf 981890277923356688) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 981886979791339578) (lf 1990885) (lf 1990885)) (node (lf 14020102025499227619436) (lf 74770817384456) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1564823) (lf 119857706909736) (lf 9002839868166017318962) (lf 1564823)) (node (lf 11806492703664705568800) (lf 864776895999770652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 1004393985495842824) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 990907375869902856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1098968476816801812) (lf 1006706695)) (node (lf 15906201741) (lf 1135014320964337722) (lf 1062977068562481256) (lf 15906201741)) (node (lf 22280749068) (lf 138546787287080) (lf 22280749068) (lf 22280749068)) (node (lf 17248952557) (lf 801731999512805414) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301739535) (lf 3342701) (lf 7453232293481722200100) (lf 5301739535)) (node (lf 64325524299797) (lf 85764591550480) (lf 64325524299797) (lf 64325524299797)) (node (lf 50033349713947) (lf 864790090944610356) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 134155385471092) (lf 2039929) (lf 2039929))) (node (node (lf 6107127819) (lf 136352529055760) (lf 801731997163995174) (lf 6107127819)) (node (lf 33539064487979) (lf 819740897712603164) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 1080969471202066496) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703836) (lf 990882087102087176) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 319523) (lf 819750800632234030) (lf 7748542335944778924082) (lf 319523)) (node (lf 1026930679425286276) (lf 963856088607408156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 1098953083654496264) (lf 7315742763) (lf 7315742763)) (node (lf 3457297) (lf 909804095509004300) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 120958224842772) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 1116999922857476160) (lf 8707908148962381332554) (lf 16040452263)) (node (lf 16107815112) (lf 8855247898978539700270) (lf 16107815112) (lf 16107815112)) (node (lf 16443662547) (lf 1098983323579875366) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 3449251) (lf 8707664933691781955620) (lf 3422724115)) (node (lf 31339772796951) (lf 5637472272) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191345281055680184474) (lf 9150666023434607001652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018101) (lf 1062960575552520266) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537319477261) (lf 107212853379100) (lf 891820489499525158) (lf 33537319477261)) (node (lf 1126004372998013082) (lf 783712103512260636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 927851480844189768) (lf 1892455) (lf 1892455)) (node (lf 2056415) (lf 7453286321284087955464) (lf 2056415) (lf 2056415))) (node (node (lf 15369412773) (lf 1116999921649516590) (lf 120959433900088) (lf 15369412773)) (node (lf 127008023109831) (lf 1116988373152940072) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 1098955282677751820) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 747674507984289804) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1062957273595084812) (lf 1204357)) (node (lf 31338833174537) (lf 878304194132918326) (lf 1098987168514752572) (lf 31338833174537)) (node (lf 13490512009) (lf 1135007169977434152) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 127550328659988) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3473751) (lf 111063828348948) (lf 5033271307)) (node (lf 133603213615283) (lf 117660831105108) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 1116988373153251374) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641320629) (lf 1099000916973879352) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980840616371454885892) (lf 107214597963811) (lf 120959433736228) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 1116991671687872528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 7379562422871689527354) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980599003) (lf 630578718649188360) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 100066497314856) (lf 7453313361573549899818) (lf 188431)) (node (lf 516143) (lf 819740900531290140) (lf 516143) (lf 516143)) (node (lf 66527500755017) (lf 981902372954128470) (lf 66527500755017) (lf 66527500755017)) (node (lf 17249050865) (lf 909834885995773960) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 9003056020057410568204) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 878307492936286266) (lf 1098987173883838534) (lf 10994736874783047434250)) (node (lf 58829174300683) (lf 1080969471201902632) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132323242088) (lf 1004411579561197604) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946263563) (lf 3195235) (lf 1062964968028782612) (lf 1946263563)) (node (lf 64325524299827) (lf 1135026963804553306) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577650899) (lf 837768492375031860) (lf 16577650899) (lf 16577650899)) (node (lf 7986798647) (lf 122609640964178) (lf 7986798647) (lf 7986798647))) (node (node (lf 1515671) (lf 105557613084688) (lf 8707908128071660404772) (lf 1515671)) (node (lf 106115288719541) (lf 1135012667535654928) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990887) (lf 7600959383852160712768) (lf 1990887) (lf 1990887)) (node (lf 14020102025498824900668) (lf 120955406024712) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1318945) (lf 6442999848) (lf 1098976173398392882) (lf 1318945)) (node (lf 1153027620231119008) (lf 9150449837458353291292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388489) (lf 122608700948488) (lf 132506789388489) (lf 132506789388489)) (node (lf 3482023) (lf 1044956068956667912) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 891803990382395412) (lf 4764852231)) (node (lf 15906152589) (lf 107215269298240) (lf 8707809067571555745862) (lf 15906152589)) (node (lf 12322920488879339945998) (lf 1080983764853276712) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 105014501015590) (lf 1974505) (lf 1974505))) (node (node (lf 11745222791) (lf 3457393) (lf 8707610890496253411364) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 864776894657298448) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12765696389844702937114) (lf 900818887963639860) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872528070710259515496) (lf 120959567388742) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550643867) (lf 107212853018652) (lf 8560090982201348735014) (lf 12550643867)) (node (lf 32439015923739) (lf 927827290380107804) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 8855401031261475225664) (lf 7852564517) (lf 7852564517)) (node (lf 1056879) (lf 6272640657369000624136) (lf 1056879) (lf 1056879))) (node (node (lf 1368227) (lf 864786796906020910) (lf 8560235103986494619698) (lf 1368227)) (node (lf 47834058006599) (lf 1134992876326617116) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266859) (lf 738667311078342668) (lf 8255266859) (lf 8255266859)) (node (lf 3227925) (lf 1062926485121302540) (lf 3227925) (lf 3227925)))) (node (node (node (lf 22541129293829) (lf 3359055) (lf 101159096746004) (lf 22541129293829)) (node (lf 1581231) (lf 1135014321366990912) (lf 8707908153360427843666) (lf 1581231)) (node (lf 1728595) (lf 819750795330633774) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 107763548807210) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422773267) (lf 3187075) (lf 7305739405685070168100) (lf 3422773267)) (node (lf 65424633258023) (lf 131948911853584) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 9150422830154240180278) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114361) (lf 1062964973599031378) (lf 16712114361) (lf 16712114361))) (node (node (lf 10478020867438799962132) (lf 89620667432988) (lf 1044942876830400550) (lf 10478020867438799962132)) (node (lf 68723839311931) (lf 6715425576528734748700) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 963880277863219272) (lf 7047274535) (lf 7047274535)) (node (lf 2023615) (lf 9002812823478508863496) (lf 2023615) (lf 2023615))) (node (node (lf 30239724216359) (lf 878301994975412276) (lf 7748524324844804292664) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 864790088797028392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 122607492284436) (lf 7584194661) (lf 7584194661)) (node (lf 3227941) (lf 8560036924712169029644) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 8560181039900245147660) (lf 1204359)) (node (lf 57728185999397) (lf 927848737836482614) (lf 1062964968028782652) (lf 57728185999397)) (node (lf 15638012101) (lf 963872580610506792) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 129749620350996) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3391835) (lf 134153572876308) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 136352529055828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135158293) (lf 1135002771931267118) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 122608834625596) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691175943) (lf 10939072528) (lf 7748524313849688014884) (lf 3691175943)) (node (lf 1515577) (lf 1116992771199516688) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 9150449853951027707962) (lf 876645) (lf 876645)) (node (lf 16846250203) (lf 990868892962357256) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 105557411561507) (lf 909834888277475370) (lf 1319055)) (node (lf 1564847) (lf 7379535384781250838556) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 1117024657037197408) (lf 66528037642313) (lf 66528037642313)) (node (lf 17248952513) (lf 1062957273326649352) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 828752495148040212) (lf 9463472261)) (node (lf 15772016811) (lf 963877535123947578) (lf 1062960575888064586) (lf 15772016811)) (node (lf 129206509461643) (lf 109957605818408) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200706664) (lf 120957285687332) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 1099005860212703252) (lf 9887580933094851559428)) (node (lf 33538930286629) (lf 138549404860512) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 8855274923874838855732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 127556503724136) (lf 16712130775) (lf 16712130775))) (node (node (lf 1515657) (lf 117660831105040) (lf 6789167522324991524902) (lf 1515657)) (node (lf 136902151184567) (lf 131948912214032) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925315) (lf 900825485033406528) (lf 1925315) (lf 1925315)) (node (lf 141304224719085) (lf 6125057697579801018376) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346513) (lf 136347495235619) (lf 120959433850930) (lf 4362346513)) (node (lf 680003) (lf 9298059818845317169180) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 1004418174752014344) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260681) (lf 9003074032256896827400) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 107763548373012) (lf 10134560903)) (node (lf 61026049810471) (lf 105559559241763) (lf 8707908146763358076998) (lf 61026049810471)) (node (lf 13893197967) (lf 138546787385384) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 122608701194278) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 3178869) (lf 6789203550022498926628) (lf 9346855575561)) (node (lf 134702591025317) (lf 1134992876326060048) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003542139083) (lf 9150512901047276126260) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 1062972120894373958) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550627467) (lf 819744752848519196) (lf 882806693174902822) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 85768349745180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638241445) (lf 9150566950839874437184) (lf 15638241445) (lf 15638241445)) (node (lf 115457138689183988937637950) (lf 7305658325498614562824) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 29139809902597) (lf 107214061338670) (lf 9003074055346641010738) (lf 29139809902597)) (node (lf 98530627489893313900199942) (lf 837765192095219752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 107761535541260) (lf 15906726091) (lf 15906726091)) (node (lf 3293463) (lf 882795696313630732) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740205138888510980100) (lf 3539279) (lf 945857082320945172) (lf 9740205138888510980100)) (node (lf 16107700398) (lf 109957605818435) (lf 1099008066215379052) (lf 16107700398)) (node (lf 63228026200147) (lf 7084387489496965791790) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 122607492366386) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 3416479) (lf 8707691955289546227748) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 900815587817930768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 864791190456238134) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445854497302812360888) (lf 134155385667700) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230797) (lf 1116999920441557020) (lf 8707755006783841157158) (lf 121506572230797)) (node (lf 35738221977629) (lf 7600869292068403839004) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577798375) (lf 9298276015816687157320) (lf 16577798375) (lf 16577798375)) (node (lf 2105473) (lf 7748461248061741924360) (lf 2105473) (lf 2105473))) (node (node (lf 100617059360903) (lf 900827139937992756) (lf 1044956072177893432) (lf 100617059360903)) (node (lf 57729259986953) (lf 981883680853491752) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 13154115604) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162407) (lf 9002812825677532119052) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p33544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c95753d381de0a2c9968116a7a3019410553cf8a6e1a92404c8ef10114f3641a889991622262418c8ef10614f2e11d8368a793055c0c153ad840e0824009852b03e545ee9d6917aa78f060c0ac84f8a78b1f6c47153c38b16160c37f53c18bfe18142a453bf80da16341fd53bd83b61c6438982a6a777035c069802ea77314e4011820aa76f0e74360812906314ed628287930a2d4ece0e29367270a022401753b186ea4e829d7c71709ee1d2a24cc3c709314eb68b9849f20a94eae24f9242a753127c92253a78f1614249cf8479113a227c48488ff114e224c28b818f09614e962ac85c0a7471e2c9c681bd116605dc3f4c8590fd14e860e1937ea73f0544388847909a94e7638c836a8a37141428d43d180860f429cdc50f09914e662c185c0a72f187c30e8548a72b0e740948314a72714143c5851727231b5c9c7c8ab11db23bc476538d8a0a06f428b538b83763074624837526fd4e267c78f3702e23c7a9c3c5830b79126633d8498a70b05540608182a7071e5c9c0c6090e9112660828498a6ff14143c9851726020eb2269c14908f2134a537ca6f06ea29329bec3c50bd215229bdc539004608321b6c39b06d94de60cd81a502814dde2e780950a5208dc45f8815909620529bac1a3036205021e9c04907a54dce9b39371838a06940c2536fa6d24db6030820ca6d714342878494a6d3162c2c3877c8517074c1455367838a05029b2c71906d94be63cb92f8876f1e641db5363878e12629b0c57500aa4d7e2d588c78106231c3e0c8a50f814d76094831aa6b7075c2c18208a6b30e640e483b6a58b03341ca86170f1e4c2431e8817a58a205a9abc0cd04c915e62bc866305ee14a40fe87b5117d0dbe1cd836ea6ab0e6c38c836ea6a71e043438730a6a318ac3138548a69f074404a8238a69b1e0c398534b873619b4338836aa693074404d8238a68f15ac02481f2a68b03c401e82d1093e4b449a1d2cd02291f6e45287daa6831954323877ca67f076c09380fd041a14dc15147dd90961f727d7cfaf093e3ee299ec5350a6e1c9299dc52d0a5e1c923dbc58d0f6d203e087817684071dc43b6820304e9200e3cc874c8f9f07043c785050c2e0e5c066834d114e22b448488d90fd6205c48387cf11ae4ce413280e701d218ec31e822d0aee014c04a80330b9e153411c8813101e229447387b11172200c008852903fa046c35a81990ebe050c380836ea673185c1cb80cd04c54cde3c383aaa66b14143c78518a667154c01b92e2a66315542e781d1012a4b9411b932f901a1fca996c8210fa94cae98c87950ef94ca61e185110a1e0fea993c09b046d208647b8820a64b041424e42ff872a0bfa97fc39125fd4c8e0518442a643242440b531f8a0a14640ba931d91524c6e47f87e0a6331c5438985488417075c1055317814611123dbc1d70f6d4c561cc83b6a627156c37a85bca6230654073530f8e2e13dc3a6530d8292135a985c6170c794c2630b81f704c94c1e0518446a60b13dc3a753038a0a070c97f851926032154457c8b1115d4bfe0e183aea5fb1c440a8835aa5f70e6c39092f98c3a1df297bc50d07361c8c3be52f58cf60414151418b8cd6152435e86a8831306240cd818aa5e715440f452f18af6016c1f148f98fea1ef647c87bca5df015404152ed8e4e1402975c7190ef94ba646687f6a5cf08840f352e5839a00ec0f552e3839a4b8616681ea919b239c46652df859a4b763968692a5b71b2c0988318a5b3007400a808c90d721ac47b87f2a5af150c29783d2a5ab19e439182a4a5a7127c0788116a5a3155c16881eaa59f0efc32e80f109194b363fc87d991a21f62376c6e30dda1df21e7c047079d4b2e417890911d11be638b84f08dd31ba437c877ca5930f142f480ad08894ad612892b4a58f1c841b552c18a4616a23ffd2c10ffd1d46288862d08cd0f361e083cc8e9f1d3c3b08750900f04a419c81408f6b1ed44034805900a218e4528862a58b2424469485b91ee21aa3d2c7a510b54b0e42d92c191ee2302439c8d910e54af61e092bc901b23dc40652bf8ac60f4a95ec4190799001e00380030b9e08da95dc12b036922162e785cd233d1ebe3d788848013002400088c38aea0f823d4c7a91185209e3d7882690bb1ea442e52b987820f42400c80111f2208a95bc3c107a54ad61299016a56723e440052af8aba4aba958c55f0ad6159492752af8782106c1e752ad8cae16fa955c7890db54aa61e0840f07a14a8e9518fdf0aba3f8a953c8f70ffd20e63ff88f71071209641292a591ce203a951c55f0ad64052950c0eb253f22b494ec8d90f9d4a6e097812d005d4a660938125005d4a5e38b815909e11ee606680e88f6f01b410643ad87220eb2356c6170f1e141c06681c10a32229c45687b90f6e22743e788d709ae039c225863a84d3029413482448d4f1ab429786a6982b4a5c1978321065a305294bd2971a060c8c61c5297864a0cc4605529582aa05642235293a3d6112c8f95291878a0f04947d20908964842946d203059a43ea0f3c1cd03cd4a2e946928b251e443c15691b6a51b4a3416182ab057e43c2947c2b1058e4382945d28b251b4a3415b82cd21bd4a3688082b3235d4a2e87991ab0576479a944c06500d206d2943d285250e00cc01b8fc0a50f4a14792803b1e194a1601a8039007a3c3a941c1c30755) (ReplayFast.packedGroup 6 0x39c0668c71287e334ca0f839106ea33cc18f8cc104764de49aa543f837202f49a488ad253a039c066827718e150f6638929d287150ee0dc9303282b0df4a0a5439819a039aa1bc8ad11ae4a744539321019a185c98588fd043603a2a0fc383283d4aee28792baa86b1e1c1d6873328672344427486990d222b29eed3dd0c7550c602383cca85f0654482542da53e146aa15d3210f9150a60d68140a84f1c4421684d6a84b08fc2f55423863e0502a10c0d108b1507e0dd937ea83b1c8c27a541b8c0e1522279c50309e550661eb94178d7204842595415828e06f4454931b017a05e2a09c12906314fc630a93f0a8230334482c3ad27f2039a3f4c7330fd224123f2c1790fca039aa07c15109ad337e30d8cdea81b160ca05c061041550262c1820aa80f158c1e554058f0e0eb2a01c15909e550062c683f88c7f1c1c26b46398c7e1d5c31c53ff83764ff63c883aca7f71ccc3ad863aa7f31f4442a53f78f260eb29fac04103e54fce094834aa7e3033c22b53ef8ab617029f6c8d70c794c760bc931d0a35237642b88dca7d701049ae53e9826a06d29f3d35701194f9606380e8a7c7052438393e188f213529efc6150c794f7628d93db915e236a9ecc8770f914f2e30d8264a74f03a4993863ca73f05e407587e5a53a1f929bbc8d111514dbe9a4929f01d14d8640a87eaa6bb157c0f9535780ba017c0da53458f5a1f82988d31102f14a869509348a67f066445c533781ce18ec993c7d311b94c7e2ac938691b31c1c46c530d819e03a2981c7850a354be6792849f1ea94bce082867b05494b8e39885530e651f3e1cd87cea5bf07449bb52d18d624e9a941c39d26b915e60e7857892270ffc9b0491183ae4dba487c1bd263d134e28384d28a2f1e2c28b490d8aae4b7a1c8c3912605242e1cd93ca9213141c9cf49078896492a47fc71525f123f61cb935691ef04a499f48ef87224cda473c1cd268923862ec932691b3141c98648c38776230a458c03d25a122962ab92e291430734979428783a60a1a0f1c1cd03c50ebe1c883ae84c70e5c131423583a208d211cc1d1047108de0e8823688730ef421c47b9837e1ee21eec3bb07b90f8e1dd83e286030e5418041fd839e07f20fdc1cf03f509961cb826486070e5418142fd872a0bf217dc39505f509861cb826083d307340f441e5839a0792119c1d1046507ae0e681ea851f074c147428d83a60a32144c1d3051121661c8928287570e441d543a987220ea21d3c391074d122e1df848a87bf0eec1ef43e187760f821f2c3bb07c9121e1df8486891f0efc2474489877e122226bc50709ad115e285845689a3141c26847b390b21eca42bc85910ad20de42c8836903f216440f480b90b2202a3e9c8590fa506664588198911f22c444747e791621f9a43ec8b110f9212e45888a08fa322c43e8401190960042424c84b10911ff642587fc8f87212c3e1482b909620aa091c8a502451eb645287ac8f8f22943e34887914a221a46bc8d911ad21ee46c887a90d32364434481b91b2206a446c8ef111920b6477882c912b23bc44a486791de219a468c8ff11f9227e47f889e911723fc445487191fe21c241ec8ff107922d648488b48f6324243d8489d92122272448c909112121de48488769077242441d482f921220ba45fc8d111c12116468884490db239c436484391ce210a3e2c8e70f891fb647b87ec8a3323dc28c488191ee22023afc90f0ebd22f6489875e9177242c3af48b992221d7a45bc90d0ebd22d6483875e8a5322ec29447f1917214a23f7c8b70a511fb645a85288fd722fc29447e1917a14a20ccc7ef03311f7e3f681988f671fc40cc47b18fd60662091c7df024500463d980108f5b1ec400847ab8f5a00423d3c7ab00211e8e3d380108a331e8c0084177837a141428c88a911fe1f840a3817711fa1c2439888a7121220ec15e835aa5c307342a992e086bf0e4c1af435b87260d6a1aec39306b9136628384d889ab141c26a44ad8a1212b2258c509096112be28484ae8967142425944598a161162246c3bf0919144e28285128a2b141428a52bf87824afa9dac1c327694e761cd939c87a30f041e846f98a1a1be21dbc399076d4db60eb936c87a70f041e9537d83b24df29b2c39b26c94f5e1a19358a693070499a52ff8f264bfa101c5d92691035e06b8202a6470f1499153258cf64c92983c3c5260d4f562aa92e4a5ab076c96a52fd87264bf298bc3c5262d4bc61dd92f0a5af011c96b43cf87820f3a9dfc047256d4b1e1cd92c6a52f13dc94b4275873e09d20f9c1d503e5119e288846689db143427643cb87820f2a224c3c50891110e1e2844288830f142204317873a0c5a18dc39d06350c761ce831c892b0f1c24a437187360dc21b5c39b06d50da61cd8368841b075c106420983ae0822107c1d7041d09a60ec8268853f076c14f42a383b60a8a24ec3c70939125e1e38496840f075c10343f987860fe225fc50f097d0c561ce831486330e7418c42a783b60a9a150c1db05410a960ed82a4848b076412243fb87860fea1fbc3c307ed0fce1e183f287eb0f0c1fa4445878a1112223c3c5088d126e1e3849a89eb143427a44f18a1a13c2277c50d09dd13ce28684f2a52b0f1494a53b787864efa9bdc341276d4dae1e3936a8a8f151c9bd534783aa4d1a97ac1db25e94b6e1ce92daa55f)) (q (ReplayFast.packedGroup 6 0x4ada966c5350889398673082aca55b1ebc4304e6f91f2020a736c793072139ae47c81e69cd321743d14e65910e1fea730c39d073e4adc00982069cb71eb43fd4e4d873a0e7c2c6806d041d37d61ce839f26b5376601e82c525990ab61568df49b5b0074062441f8ab64ab21eec45b25910f462ba83dc855b107c1568e6f093e396c73283d10fe61e94a808e6b1bb214bc20c83cd294a005c6d68e6126c5389e26d93069bb3396c3b4c41907950ab67348e4d0ed2389c01e82ad05520f443fd87db0222376472682ad05521da4713803d07a21fec3ed811102ce1a842814e5380c60fe220fce4d07a20ab415487691c4e00f49a143d18ed2389c01e81cd055a0aa40f588b10a9615447378e5b1cd60f446d687691c4e00f415682a92a0a15442aa8e6b1cda533410e8e530dea193420f85c2aa0b1da471382ad055207aaa81c4db09f1395e2b393be9bb3395c0b88dd9277e396a726c0f101de3994a7d8e4caa03396ca7fc41f29fb15741e554fb87360e74725c1050cf60a9a5cdc5df0c190f4620d83d0971f23342fe40058006001411c882505191da61288df51bb20ab43b8839b0ed206840d48253048e39b472b81831c9605c45cd8b8f1ca60b7c16c8e6f0e923934396834f17512e6e72b8e6d055a1dc41cd876907322e741a78e4d05ba39bc3a4872d17712e3e72b82ad0ee20e6c3b48b8f064e2d441a783771c9a53ec5b24b8f9cae0ab43b8839b0ed20e745c7834f06ee39345cd94fb85ba1d22a7cc6710541330e1ba8cc2a9ef0d3ca7ac5cf269d53ce3e287f6a9e31d1435354ef96f62de41bb8b8ca59b045496688a09cc3129c25a8e6129db0ffc2ba805507c5537608a92cd03d14f362c083f8855b0e6c1ce94dd1c4e0ab472682a125ea19c47328df511ce39ba156d4dd1c4e0ab49e68e57073a0e64653839b194a06840d4834f06ea392c5bb8249030553ae3ed8114a9d30e6c1ce94e585420a7c29794e1802e07caa6fc56729b3010c95b53cda9c20c7ca6e8e2729b21b3ca6f86fd027e13146fa8e6b1b5a00f42a8822112262ff435c812129724f3425954e1a9b206bc3b481a10eee538437f84c71cb653940a054e797f60c9c66454e58aba0f42a71c65704fd5386a6f8e5329ba389ca6c81af034205043798e6b043e30041cc8bf70f260e7c5ed807115c61ee494f94baa9bb4d1c72d54d9a9be0e741cc8a0f0696394c194832b17ed0ab6a6c8e4d073a0e6415682bb1ca6537473754dfa9b23934a6f8e6f057a37d2a6fd4d91c9a0e741cc8df5055e394ca6ec6f70695536e020856903e553661cd839d05420a7c2978671002e37d40f98e6f05a2389aa6bc39d073e53560308206a9a7185c31d54d187261c2445a54cfa99e33141bb8cb2a99f0dec1c08d16920b1e440df89048ceb19e433a47338e121ccaa66c03d03c5532e05e81b902f153262b383cea8fb14643ea8114a8870344a2148978382033ca3e851a90f7033c44b889110f6229c22c87572975531e04188f903d153160b1872309e151ce3c29472a9874fe41d754c1828e1c241ad54bf8f2652eaa5ec1c119dd52ee0e0851aa9731ae40908300a96f4ddc39b47e986fa1fa2a5ac8ab115a23b446b86df0eba18daa59c837116552c694d802f05260c62a57c6150c7552b60de814926394f7e2d093dea95704c425f54a98d621b6aa53c1530305241e8098907247503fe08180ff0369529620e945ea947109c2e154a186860502a4fc707269952761cd81570369526e0ab836ea8d70484a35549986ba20f641e884ea7ef070c9fb54978e22503aa4ac15726c933ae0a4880e971706e43c180bd19d5171645a8b8a8b87170c29585c4a8971e0c0e0944aa62306e43e887e72621524605e9490a92706e43c7944aa92306e4981948fa53e039aa46c15719b1522e11d836ea913048435c8199106a0bfa602cc0501cd521e02981fca90b06f498154838e0e1ccaa40d4370f9d51fe3b592d5063151f622b947b90f622b2a3cc3150d8a0a92a3bc28325f951d6141835aa8e7146c9bb8730a8e30bfc41b88bca8df0f1c1e284eea8db055c0c2546b8d720bfa43fc7b310fd51a63f3883e8fd3051c38487e902f1519e11c805328cb1eb44095463808e4afaa30d3770a35517e02183cca8bb14b429e86a8a8b7225445554598ab61aa2a2bc8d70c71515628d929f2871514e0e28186a89f227c45453b3875a4e9e0bc87e710a933be06780e699d717e46794cdf825612fa66cc23b26a9334e31d88db115e144a656c15302aa00ba638c159030d301694e87de90f3227c43c4b8b91a618ea58bc5a300f64e9a508c15726a9283e5078b1719d6070413e827919a630146388793019a146c1c888a7115a4c8494e80e900f6085c66c88fd08d2337a507cceb19de1e3c5c5944f073e09dc6028cd308e211d428880db1422283c1c8831f064e32b40e28129036a054c9bc808b27651ab60a887110d5951463b1876b0e99513e6388ceb19de1e3c58b81c128963012a26c24504b1512ea1b9348a8931e1c1bb8904a88f1b0c3be5445885a510e30d84568ceb19d43be54418c36098aa1fc7a90fe950f694a8466a80b179c12253378a321fcc0f54cf3819a185c99b4cc1870650125c5cb17171602f40dc8ceb198233bc13e8cd30f26146c45682792879330605e81b90f1e4d2495088a9115a01c498d929d2622) (q (ReplayFast.packedGroup 6 0x99c1fc956d21b6129c87c81d111c2122c4438812a25714ac10690c8a20b0b3c96e817111c61f6c96948c387fe01542259105088e11142658455091a4ab44615105a1f20c148674c3d8a56152c8c0865d01e214bc29683bf187a0aa416782c9054655dc43288891192122c24684a709960fe422391050aea0ffc02a83e10b5229e421687eb0be244aaabbc2eb0f6a47ec864830521e555ce245848d094e132c1fc84fb224130f6295854b23021974078957311be238c44087db09164b4c2538171187a0fe41ff9104aae7152ca43c65d01e251f634886cf2af61974078926faaee122a8c0c0f11fcb0b447f248e581e246044728fe584425372472d1811fca49bc4725343860a0832472c8e525ba3f72937d18101e255e2915c7190e9147ee2bb9486a3030b441678fdc8227152c018811323023c8a8c3c57507fe16aa8c0c0f11fce0884a6e87dd8596402a089c0f10a9600c4089913b1f7e08843ee8dd9859648aa3eed4dd2275044e01881131eaa12240788f5527aa1fec3ed811702e23e52244c2cb1f29044e078852f0a5a152c2958031002a0efc244844b225a1114ab68455224a15d41ff805507c229e443287dd002202dc089448981e200c400b80150026073411081e71bb21fcc3fd88810f824d0c15482b9059649bc029805523020fe425384890996111c2259186a30347e48e692a32301461e8fd91d3230e4a8e18282a2a4df220495387a50062005c00a8013077e146404b926f05460bac95183ff242e0fe4253848b0912149426581fd088e461c18291faa54702d4040526f802a004c8e98447088a132c22a8489094e0fe48e6903587fe230a21ac54b2ae610d49409139206e40d4894c2cb245140d6078803127aa1fec3ed811702e248a221ac0f10a5a14ac0188015002610d489b8fbb206a0b44abd865d01e200c400a80130916123425384cb07f2111c92f926f00aa025ca3e44358cba03c4296852b22524a8c79082d12afa51f4abf848d0996111c21a9024aaff0b44abd557d81e2015480f83f9094e55ec245547d85a2073407883bf28f944a64739129059e442a894c8e70cba03c42259129088e132c246957b911255e63ee8114aae742f485f904b1faa1974aba93d50ff222fc34895730d9e55de25384c8aaeb0b3484755738cba4f543f987f9110222fc243869309961c9c27c90b8aae31dac3b1956f8d421d22a55c6cb295555b6296852b08b60fdc00e8444aad707ac1c588430fed090601d80371e31057e120815f06d1559e07d82b3051a559c0f54521807a0d3c07782391022203441387f3051a14840f555698aae197c0f4828b2acf20843f9556583764ecaaa5c0fb0cd212320b6c16d1d3132962b086aa82db05b46ee42f5811e091211ac0ef022105b67188eb902da3ae474182b3055a0e6c1ce839f0492329473a416d9bfa00f474182b31b460954762855503d61fcc3fd87f90fee203441087db119a0bd442280ef055a0d3c2e7816d050e08d40fb954a85eb092473a416d81de0ab41c7834f0b9e08d411c828d07120e2c14385fd04be097404c86630cce1e440b682f5267d558e007828caa970aa41cd83992a960442ab0c7fb2abf1f6c088555d8dee1aa2aadc6f70d4d556642b88f4994b0d3c633cc67194a07dc5fa484190422102aabc78d0db6555647a8857075d554e3c683aeaaa314b429e86a2a89303340df9448aa9f116c23655498a321f52aa0c39b073a19c416e82a0a9d30b64a744eb99d7238c41288ddc9d730774aa0854b2a76155c2aa8ecb1d8a19c4aa48eb8aa9b14dc29785c0aa970e0c60c55498e8a1bcc351554587360e7433882db054155061408ddd1bfa550415482d12a45550612a8ec51d3200f4a7d8eb307360e740f587fb0ff21f6c45f92dd1d9619c41538017004a547c0788110a5bb127c32e92dcaa7f01c40a0553d884a11d2a90c017004a0312a8fc1670189544e1cf839904fd53361ff92ee800b0d3c0024ebf8aea16a2754c8f9299937d6337936290530d3c73a42ad855a37d44144e61812a025c73a95131d5d36ce16381e890533984156951f29ae36cc1cd839f073a082429a8207003a09140eb93ad055215bc026952b2a823afca9e8e4d1d523a3c7418e7507760ffca9f81d31bfa3b2c74c80ef0cbe0d3caa2828d1d5e5484414554790c61f82aa2c5d926c2080aaa1c78d07215506a6b831f035d54f6a9e8ebeaa7f075c1ce839f05be4eb20d7c1af03420502a9ed4d703ae06bc0d0839d073e153c76593ad05be0502a8fce612a3e54ee75f85511c6154e629a860caa6f15bc104551f855a3984a8f55358ac21a8c29e860caa67534c40b88fc9a1f0c9c687553180aa54c2a63c03d043a531aa98c221298d54a62638a0eaa3b0aa4a948e312a3a3a0aa97d43f0b4d54864319521088954ae1cd839d073e54ac103552d8be21fb2a95c01f054e14dc104552987360e741cf952785420a7c29b9525803e083aa91c39b073a3b2ca7c8e82aa3f547c75f552188aa0f82a8fd51f29ae36caa8fd51f044238c2a8fce4d1d52546c718551d85663a62a8dc03703ce54661ff8e6f80aa39baa8bc0552a2b1eec041551387360e7ca88c5e9015a0912a87c7c30105543673781e69cc30ab41ce839f1cc214ac1044e659cca122aa85c03705762282a84d43f0b51541e2e787ecaa0b004c95c5501802e) (ReplayFast.packedGroup 6 0x412c79c8fd52aea07349ea90b90fe61fec3e0844b215e111c22284e109be024c109905b0416096c133933120c1024e22a8fd5089642bc3d28e191c3a0efcab6845d08ea429402a807d01be038432c877d0102024c05a851881271abc7ea8e1b1c2e03ec07a847d20e206643d983e5106a22cc2bd851520b60c0c24080bd06222e5a040c3bf01f2024c28c404f8a560efc0278f3b1e4a3cf478681cd0cba044c79b93d50fe61fd43d485950102112c2918f34810314b42258f35088e111427080808b2b0854793820b04b6099c9988f288a47152cab68f330aea54b2040cda91b4e152cab6845f1e6615d42d386d51e5a014609e81370369013e297852d0a9614ac443804f00a2020482790b3044211140f384550fe61e94877845b21510206296854b0a5602048239049088e1114270859508aa148a2cacdf31be2088c10d903f20760834105826d061615c609e81b48a4755b482283ff00aa43bca8788648103073411081e70fe61fec3fb87f50f821f1c46687a90ae242b444087a50cba0efc2d690a107ee0fe42308463094e12f425d85d10a461b4427d8167017e17c400587ed0b2a0202368c4cb091e003403e45d589f205642814523a15a382c70784770baa1df43bf85230bfa1c9c348c4f90a061a3e0ac84f48a47382c7078e0d1c12197429185c90b96169c36a868e8bab382c7078e0d1c12197438085d50bfa148c2e485a70daa1b4c347c6d120fa22e409e884b00fa06d4006814309ae123a2e8ce0b1c1e037c07084750c6219643be87010baa17f429185a70b5201d42e845d58e5a422a2e8ce0b1c1e3834704865d077e1b5436986d10b2e41f43f6813d0b9202d40da88b90a32050c07a81988b5b43bc22a846c8ae308840f387f50f521fe445f87fb0f8e1fcc44087a50cba111c22284cb0a1a1154877857100160034029848f055a129c1fc90a309be117426486cf0ba2140c0b380bf00ea11d431885ac8ba31b3c39387950d1e1df416386eb20f515c611081e70fe607341df85710a3208840f387fb0f8202d403e45718442079c3f987a508aa43bc28687f50f521fdc46687fb0f8203d407c845b2146138426f845d00fa428c7018e051c0e037c0708475033218c432c877d0d5e120428187270bfa148c2e485cb0b4e1b4c45c4481838a060a028d04d21624b9c22287f308aa1e94877845b214d013e1df842b012e112c860904d0cba073497387f31042013c29185d10baa1764831805120e60aec07d828d0a320d34029824504ce4172028d0c1209a4b9c3fa87a90ff222fc3f992a7217608840e6865d1c46387c1df847705020144240805323f61464175811b05460a9c1b1836105d213d418f85710da61b44a3845718d221a3a240d0c104421204267c4350b4d120682e86d521060c14153823b041d01461669090809f4b9c3fc8845117e1fec3e387f310b642ec0e6865d1c46387c04b83bf0fda15cc2b88575214e0fdc22a84390996120426784cd0a32014402784f909f61c9c0b39091059a0e3434780bf037e1e3499f48878a9614ac7eb8fc11fb2088446187f30fee3f4c46688872a323f32443c3f707f2129c443845b1f9d221e22a888110b619742e68887099610e4007848e910f13e4346c7270bfa10d63188474816f00c400b8015002610d405b88870d1a3f5c7e08fd90cba230c3fc88bf121a3f22461d2e11f911a36297852d0a9614ac1df868d2182413432e81cd0442230c85388e111cb1fcc0f348e18aea1e943f690ef085e115422290b09187088432e83f9094e239483981e711861fcc858888111c2111a472c2210cba03ec732950a918708840e6865d077e079c3f987f9110222fc243843309961fb485d857720ba230c15482c705460c1484148c38d261a4639384f88d1b14bc296854b0a56230c348904f0d1a4114ab6844b208d1a3632e83bf0aea0ffc53c844b208e111c22284cb08aa43bc430885d117e1ebc3f784870be6129c34686cf09911a4611081e70fe61e94348844b2166111422d845521de42a2348c6910896197411081e70ff222fc486908a8d23197411081e70ff222fc3f988810f4a111c22284cb08aa1234243800d094e0fe481a84c90d9e1a4415482c705460d0483d48c38a5a152c46187f325ce40f42259047088e111422d84cb08aa4114aa5857507fe0154441885d07c1230e296852b077e2204461904f207a19740e980fb2a96122c26584a7088e0fe48239045012e015428c48c3910214b446190752a96112c26584472165230e2a5822103ce1fd43d481cd077e197446182bb11ca41ac2ba83ff0fda17c42d448e5aada112c83648c38cba08840f387f9117e220434986910e4e1b3c461906f099213e425388e18996121a461c88101f649ba443cf3b1e4a3cf4786865d02264f543fc88bf121a3cba089c2cd1e5d02de2a58031002e00540098113016e239c7a98f0f220a3d1a05bc0f10a9623944618fe50cba03c42a5852b077e238486d81d3057a30f43ed888725a6059cab98055016e1eb286dc52d21b6220c42e844b21ce111422d845521ca43be2ba83ff00aa0f8286dc48d0996111c22590e6987b238ca4348e18cba03c487782bd11c2238ca3e48e181e253aa461c54b0a56460461e82230436230c87f934321ad230e10d82230cba03c4296854b0a56441489588c321920c1410590f704b6)))) (q (q (ReplayFast.packedGroup 6 0x38a2368d32f040510862109026893b143c2888ec2884310846d780370442143c2888e37093a399c24f8e710da24edc72f840b0ace3c12368cead1c3e3b6224ec49d0a1e14341e39325110e125c9b58e511ce2005c00f8537057655a499482eb1d5a398c96b820f257e1b4412d82671dbe4cc473d4e37893a10846d780370442154471b94dc893b03c4077849d1cce19ec7284e3785963962332c305069510863328e9f0cca3a2471b84210da200fc7318061011a10747564e898cca398c0308041084a0232701d50903d1108621085370aa2380c24e82cb007a05c4704d56103d51276287850d01da03c424e8e66884338247568ee11ca23a242c884209dc33824731806103621dd4140813f0632083276ac2df29b53a5601f808c9d13382476a4e55860a0a8c00f93429ca3143c2888e508a3b3b8428e82a90aea15dc2b790631d12395474a82c5268e3c3274ac51d0aea375478682bf1d3d3a26813856f20c6147415485750aee3a5473886f70ace1aa43388e89056a3a7a74ac51d0aea0b3c74f451d8aea15dc74a813f1b5e409c2ba8577208e39c42b78ee120c6398c74a851d0a4a143c286803520c23c3482487f30ff620843ed903520e6399c81c8496a0e703c424f8114a0db0ce410650638a1e144420583f2a0c33b841e9c56b07a5413616f9346a09308840f450479c0e3b8281cc01f041940d617583051d1203bc1454ed59cc601849a14e519d124edc7284e678a1e144473393b71da93a569ba859108423b826dcc56905ba4fd2210c4210ece1dd4a6f86ff273536be28785111b724edc6d74e599d3e143c28893b71cb1395628785111d2a4edc72a46d18a1e14443685033a54e1eea786c50f0a223c32813ce171c0140860e092a09ff307442a695069bab380c1288dd49fcf19a407d8fcc9fcb0c141034fd7816209627e9c56b29b13f3e0b384fa9f9b0d3c1814fc18aee014c10d81fa9f5f15449734fa9848e0dba796c3fd08d93ca62a881e69e1b15dc2ba8e299c524edc71b4f05aa0a0fd270ac56b00924aa2701ce031c2921fe43f84568ccb143c28886649dfb033c0e08ee5a85a03a2770c50f0a2215dc2ba8ec39cbe4edc7564e718a1e144473893b71dc939ae3c793dc9ccb04fc7494e458aa24b9270fce571be1387602d857b07c1386e32e8da925a5386602392bf1c15385e288841908d9383e9c786de9bd737ac7614e0980c64ca26f5cdeb0bda1dbc3b3850d1c0e382477e4e0b8ede1d9c2868e098e9213e2703c56729b24dd437b841927353816a8787ea9bd738146f58f0528c63b0a702cefd1c0702c46f8c1a3035614343ee4de58a5a07ca6edc33d2629112605685e90891376633882a49b9b143427c4dcb8a1a14442218441002a14b495b4da9a78a1a4a6d3c0d12881199620b8664987b06f453c851a921b24341d74b978f1e4d2453cd3db0c7924369f6885291c350cc39848c39cd6021a443c66f26d51f760c184fa8f670f1c99246d385a207a2368cde5276e376a332c06307e9198605e81b90f060e0ca1793b28c6b1c8c0b1836e8ba301b4a0045cb8a0a1a1428b85c9a71e1b6a2d6c79725d51656077865f057a0454291d32d051912ae07f93628953016c0fd44898dfa1702181c28d104a53d20b5c16b05760af4792416b9e560b447a141698b020fda06fc2cf02e24b4a048c71709d901662f4844680af1da4027c047008601240188017002a004c23b854b0a5a159c2b183c90aba02dc027849f01e2037c0498fbf1f5e4be46e78f231b9612249ea87f30ff61fdc3d287db119a024429385250cc211ec332844b1f5a111422d84551f520f9402c80570222059c0b581690a060664393830281234f543fa87a90ff61f6c3f98881039a37346e58dd11b9e03c41df844b1f5a111c22284df08b611742658fa9091e15d425584a9094e1fb426485c90b961b3c088816702d605a428187950efa1bac7c3821f0b56169c1ed86350a3222e404881988127004c00a80170062013c24f80df01e214b42a5852b077e024c81c8fe7039a08840f387f30f4a22042d6902107f2129c291848f0996111c81385cd0fda15dc7fc82590ae3099c1054523893e152c819822103ce1fec3fb88cd0fb603c429387dd0222059c34685028127004c00a80170062013c24f80df012644ec89a8e451c9214b4295844b225a111c22284e108aa148c111821b22024364106820b0616036c2b845238a9655b4892857507fe43bc089c7a5118210d42d440938026005400b8031009e127c06f852d0a9614ac1108093022649c4222845503ce1fcc3d290ef08b6498a089c097093e49fc11081cd01e200c400983bf03ce1fcc3fd885b110214643ed87c10f8e015493183f707f2129c0898455012e01d405f816709f6132c36885270871044e1108087017a376408840938026005400b8031009e127c06f854b0226088401881e70ff61f6c078844b0062486c165809282270884018854b03ce1fec3e387c10fb61fcc3d280f1093e14bc2968017002a111c222850d08aa43bc089956d08ba3b8492e84df08ea19643be8523017a0442291c2a905720b148e691f906120a8a089c0f1093e00c4089811102e255b490b43038bfa18d431988b88227043c03e800b017d037e9409139206e44a49ea87fb0fb603c40189229012705c4088404f8a5a14ac02790bd217e) (ReplayFast.packedGroup 6 0x7dca5c54dd8afa16fa3aac3390ea94dfe197937e8c5f14dc29e862e908321041c5412f86320c5c097820aa8831e040de9440901f051c1bc880ea9b3055ca6bc29106d9531e0eb81db062d51061c286872882146aa60c76d0eca1d22a5bc57d0b7939ee3148e7aa95b1e0434286daa9431a2408780bd1fb12006400828ca4e30ca49384755852a504a370c71102a2135236ec6e10eaa1b72a44c6b10dbd521e0ac849aa8fb1e14289547186ee1c243428730a8c703740da5461837a2b5aa13c78b0d12509aa22c6890d0e313aa20c8ab115223b446886db0eb24d4a43cd0b110f242e2a1cc68b141d50ce343868517f550bea308732a84f172428954118b4a101aa01c56b0ad2494aa00c4f728054fb6012801f01b94f7614892da826304c418e53d79d923b641ff816aa5cb048425850458f163182764cec9208a4f5c89c416b82d64b929ebc2bd05a243b29e2c38310b14ede1489364a767069418e47bd8f7a1e8a9d6c78f0a254116764904a9db33b6482253a387fe4442461c03711854a4e9499000a4071cb49014fab9f763eac2258f20a6ff0dfc42c536d8af60f929b5c16302b6126a998c13106352e3e5c787f6a55b4a7c07144a98af612a2477c1bb070623ba0c6c6fd255905f637e85c282d707740b58f3d05723dda0bdc17b031a05f2997c03d03cd4cb63b687652add4ca608793a282ef1e140bb532586563402892cc370652304a872c069041941168929045057a4392984c78b25014be60b18370a5d701b410552e78aee3f043ffc7ff0b514b960b58f54a5bb1acc2e552d780d612f41fc47e3905a1f8a969c7810d0e1b6a956c6f70ad921a6434851aa55300d47a452a191d223d441788570602063c1d552978d661b6a944c3ff246921669da930110b14a06707851aa4e31acc36f526fa71e146a889d11308963f7a931d549022d486e03183f6a42f197c077828c9ba303bc6e851fb8a5e14ac1829343003e0a9a8c0c153020d44b633495668957221c2554521856a1482895c509291144a616792dc8b971e042e551058aa6441287fc6172a6543e616294c6a1ef06fca08417786f605da488d4d712213ade0808eb69cf3070473c50498aa2412286dc03b03cd16b61cd85ac81bf00e406f50bb8392528285cc0d1288942c60a89426a15f06fca1c50ad83824dfa853c1d52759145e2828516a1430e5c9844faf806e3eba83dc21b23f541ce1be94c0998306ec66048b1839a22c242cc79310b141b63cc93d6a0c7143494b4e07893e381a830c0950b9e08da823c4db088d40e62be857f0ef940d633882db0d5115c62c185709f9b1acc17f4f0d847618d222cc51b28f61162782c78f0bf252dca424eff804a005c0c080c489e305642784ef380d60fd2770c58507ed3b7e03381b483f715dc0fd4ed99db20aec15c90a89db341ac16891cc9d933b248ee82d120e13b2615d82b9217d3b0e9b4928904193ade0d581a91d5b19d41524ea183ae0f0c2c693189d3f0dcc1ba8b869d270dcc1ba8b8285ab0a0c16a4e898bd202b427b84469cf718942a44e79819a523c9a44e71819e185422c4e678ce21a8a732c0ab09c2111a731c1c72629397e30a8b969ca32424a2785149c5306f40bc4e1b8f1652a2703c03d05a2386a6e8c65f051536ae28884728b570b6c15143e38a2211b211ece070b5608f471a8551204e0f8c01e81e70ff61f6c01e88871d6e03c42868e9d0596045c0b384fb1d791efe26386a8847b381c6ea83e30b56221c6e884211d6e03c411e8db707fe00d46d58e9325de1efc3ec811505823a726d5cdd51c3e01146f081a303563a740c1817116b116ae4438dd10ede068c0d58dab1baa38a475b80f1047a36dc1118e9305be09442d581831bc23a1c1b682471d3a05c415a8e79069e2de2714d4df1c5136ae6d58e511c2e38d2728c2211ca2396670b8db69ca3537c7324dab843e088c71a94df1b55387e2b48e1e9c7b1e2ca5645ab85b616aa70cce191c560b2c73f4e1985720ad471745ab8ede06ac338830505460a8400f85aa9c170b2c1628e8c9ba3385c72f4dcba9ce32a2447ce571c3116ae103826706dd0f8e1f1888f0b560b2c74e45ab911e00f42a883e3084216ac6db83ff2a6116ae447803d0aa20f8c09f8e93043e07a42d586cf1b9516ae3fa87a90aa2147428885ab0b4e0ff431884729b97143c6dfc4250991223e1f1888f1c6a36fc287850d1cbe3adc24b936b002e007c29b852f20da07ca6dfc1b10a1e1dd42868e5f1d6e0f1c992936b26ea0c6429b936c911f0f8c0d181ab093e03c471a8e5f1d9e15a411e937505be1bdc2a381f30a6e19c474e8013008a082c74382b51bc2060c13c8a0f02e22d342d08b888a8f15a416f955c847b075423b81b103561dd402080611daa36e4a6d8e9d06323a1c08382a90a8e081c334802f047a09441298e791bc23f3476443e387c614bc9b585671cb2158c70543e3a9b21084287850d07a64efc72883e31b7e127c7038dd087c74a1c6e583e31c7a127c7038e4887c701541ff83bb0a3a07342a8822125de244c3dd87c30f7a1e9446487f521de0f8c2d490490d621e2416882cb058a042c36d851911e6223c250847b0fda10dc7504e599dfe127c7794e51aa02125a71bc8630ff538a682693749b5f00d4977449d8e9213f2210c4211b5e0f4c24e4e1f85be07ca6d7c50f0a22)) (q (ReplayFast.packedGroup 6 0x2a7ea1c8a9f0d0e2802a1cc685287119ce33b86730ef91b0e361877d0cee12fa965d2cb2959590e2c1820c99d70a0c67556418cda19ac3be5597837e1e34acb83aeac7f15a4355563da60e1c842f4836eac771c1c39753cb81a24f2a1c8c791072158e635e86bb0a91562e301958a868b1e741a28e62ac6f1e6c9e086bb0d2a1bfaa61c1bf298558d61a385c2ac630d0494154c3a98603a2aaac5b32c61386e3c5832f2aaa386ab19c43d08cd58c62dc9318902f16843c480cd2616205c850562f8162060ab16c4132c1158ae3c494bb115622b447688d70dae124e3ae863c804f009c2234087892613d2042c0870002021258bc617019a2c5ab14c6890d0a336aa99c3f32a66589e2c4877c8b7740e42dd47478a5a14f43a3561fa88a587ab12c52b03e55856a6796148ad715ac95c56238b423b223a3c7150e8d588692893a92135587e5078c4d0d1631922cfc59f180558760eb8274ac3706fc9fe56198b424792b0bc37b07023462b0acd4306e6349aad8c7892b6121f630d944310fa0992b09d4c301cd5846094814083d300f4ab081e8aab306fcaac560f8cde1252b06c5370b75582e0d38184ac13018c04656078bca11022dbc3431cc516c62d885b7263158160e483b6ac0716d42d7931890fb21f440e423d847a37aa72dce5b03c530f63c78c3cac0303c407791bcab9f0ddc5a8557d98362d541ba8c2aaacf2d4c61d837d1831381e2ab8e06a253154c894510580724412a10c78b2af9500e3c495668acb1594a0154018c365082824c0372091436e2aa90da8eab1b143aa53318e2e5002975c6cb2661341e2c692ea90ff142c43f457d8eda1d942be95cd0e921a84ae74a7994f24cd2606cc0d1a0e0cac1998cf89a0f341c1938d409dc3118477055cd8c825732affcaa9156611e454e55fd80864afaafdc0612bad404624f9010abf33204643837516d957de914916d042a443aaf5c329181d344eaf583270666344aafac16309f5334e3c78cd2abcb579488ed11d0442084c8c645878b0e0822af9cc0906ea2d3a606cc2b18820ca460655abab5656baaf8c2912739465e2e685cf232d57be9d08c3ea31f30ac7368c3e9e233c8410c8f10a1ab30dc7368c5a9ecb3d948c7913704263eea7b2d0d51ea608547b250d584424352af6c5a127594ff6ad593fcabd7358c1958cfeabd330d4608832918b9579e0e181bd16a556ae46e95aaabcb3d847a782151f6d578e7f182131fed458e10e821322c5578610b90d8abbf016c9a255dd9e22085479055db9fc6086c7ed511da266086c86950fda2f6084c88e48f991f2078a86ad0d7043644da7b1c2e9060a0b9a79fd0c71eb23d4479f82191e893d667ac821f04223d8a7accf591f05431e8638223042e087486a50c7a2c2431c10d90fca2c308841099160abb315442aa924eabaf161c1054f59842a3d628fad1f5093e47b2aeac0ef01e23dc2ae9cf311f42127c7cc538b96b24e2c6174f6ba232432c10d8f489eaf3dac10a8f56aba357447c88f47042a3d6aae8d5d12216086c86455d1842608848b5511da2f6086c89c93a92095445688a9043093e4472ae7c69d0b8157362be85590b7d572e66f84c8a65b1db43b28749265a1a649cb55b986ea56e2ae4cc2b187e2d549d88c1aab8f44946305149986a2d7c1ba8c22a1bb437410d82212185437686e821322913fce02a80531fe5561e33d9586ab8b00f479855c3949a291450b95c1865239b2adfc6a10ad956f604d8520ab771db43b2874c94f31e3c53c55b9828e5592adbc0af02c213eaadac14102561322aacc78d2ab20ebaad9c0ff092d56c62cf863cab5f1e441d74d118d623442ad6c6b305f956ae3c8863aa75b4eb49edd3db0c7156a634e86feab1b08eca4d54698c5651a434c958cab4f21c445454698eda1d943a4932d0d324d42937d26f06ee0e0c5d3526f97b20dd469a4ceb86f24bf4a348cea90d31e2c3bdd26f1c351de6acc8b368bc71dec3bc85e3048a21a405281b4ab4b3f340c9835aa63b070498e54738d0a51ca98ec0bd26395566aac86dcab472cdc1c28b0eab43016c0fe558f8702563aaccd59915ae0df4590559f8bf21ccaacec3e7097d2ee61bc837b17712b561bf837315a955f63c6957c9067206c419559b807e03123f4c7810fd156661bb838315a9565eaac94a8ab2b176c30651aba0ee46ac15c90f2ab27070c28d55918eda1d9412b8748ab1f0dec68e558d8bb6562e3058548ab13234439752ada55a146a940c78b0d624a02ac3c10509351f8e14887e306d94db602d936c88b31e1422c558583824c22ac1d58307020e0c569558395be0dfc58c55818032009c06243eb87d601ba6d6c0131b5955fe04a85cf268955f63c08d64aaf30de468f557786f2345a0afc29102bd21a6054954a880b21a420243ab8f1a0eaaabac377173d1d1e3548746aae717e493f556f999632c46668909199155a633882a2aa17542c6688d1d06f22ed2ab3c78b0f1a3582aaec4b11a91552e2f18244aa6716141f951af856a46baa98d1e720ee0af48d54ba986e60dfc1c08ba8aa5b155446155198d0a4932688c6b31a21543e1bf8373174d542ea858b8906ea32faa85c37f06e62e92a84c5e10889541e04f809d03695416009801501b954069ed93aca9d70a449b287e3834a0c6216ac1c125b905ce0a38689021e0b543f18172a9cf) (q (ReplayFast.packedGroup 6 0x35b2a19c44b012646ec22a80d1259250caa23c09304b6099ca19d0612325476e2f284df088d475e22d9646a3a30db4a8851cb812647048e4c65708e9471e3ce827ea1d719cc24d50e9814e117c22150e789be581a7b7c6570b8502deab6845b2572004c00a92cd07ed024e04980172579024e8e48f6f00e20f4c22585ed0162024ca7f90e708320f2cb3983cd016e43a48e74093a3923dbc22590e71ede112c2f680b129fe024c3b490e98a5a0f4c20c9657079a0054027844523ae1154874409380e20f4c8e78419079659cc04983cca1cf0f4c9b184b521ce43ac7b894ff23a143aea7f91daa1cf4d8c25390e71ee2472c87550e7a1ce50cc8e351cba39650ceb2994eca39314bc3b450e9a1d24724b2990eea8571e9487753ff88aa43ba7b7c44b08323dba7b9c66f1ee3136c24d4f6f8796517c1e6852d1ee63dbc00a804f208e3dc215dc2bb059a0b448335075a0ea0ae416591b6a0eb424c1599074a7f30aa4b0f53db8d8258c29acd3f901c94cfe148937a99e706e405e8cf29d97051c1be81788f3b1e749ac4ec5837a4cd4a2784d49d7314b429e86aa973b53bc5d48bb917393ace076849a9d5f192c3064e998a7a126a747c50f288d3a0e33a82a69ceb14bc306419184da082a072c0e5032203aa249c78910a2214c47688d709261b7a730c1a506d9222e28d84a5111622a2718c787029255926fec42d1bbb146ca2784d69b470dd49ff8147293133d6207846698ff085c10d86de88b3033c30d845898eb1c64401472b8f06567a130c61703ee1cac1304c678a5614dc3554b69a7b64d22417c37b105d061e0ac84f7261e09540c34829831e039a3e3c0b101cd1cae41982fc8ccf0ccc97f466383ee033430b88fd285603a22ebc617172d174e26e84948abb47d483c440d8a6a14f4152812e874b50cc60343a3ab0e52aa114c5a104510a2e07d828a871f15440f243898ee657ec18d43878bbe111a181c76b097d0bde0ec81d504b10bceb3a82e285e300ec0f594f3017d0a262ac860d050f14d429685bc846714ec29985bc83f314fc298860c83c70764b0e416f85260c5207bc55d0b0210342e040f3995a060a040ce9907360e7c14380f7055203cc71882ad07360e74040834f1d06392c75c8eb3007605bc76595451d1e37f4108817101e255840f1416f81e602041a78e831d7238c401d839d0736392c75988a50ff61f6c06f8dfc810303cc718839b073a0a247418e4b1d723acc01d80812a8a0bdc6fe8ecb0ff61f6c06f4081873a0e6c1448e831c963acc1df80f31c623ae401d8e6101ee0aa415681cf1b460e3c747821103c61fcc3fd87f9101a1f1c42282330472097c12e85d7060607e417982f10f5a020407682a70ce23b2c1c3816f033222e41d2872b07110e1e1c580bf070e1cac0df933e860703cc71882ad1d1e08441cd839d18110a2614480f31c620bdc01d816c85ef03dc15480f31c620e7c1cc81eb0aaa54ec762864d04fd0a2607b82a9055a1fcc406882106060bdc293828d0512003c0fb823285ef1fcc17b8303901a03cc9a7816c85ef1fcc41080f705520ab429385d30bae173c14482f707320e6c60c8ec51b460e3c181865118490c0e3c885c481ef03cc71882ad07360e741cf80f706063a641598c66860703dc1cd839f1d320d3c143ce752a22092c1248eaf2bbe3b1207bc0f31c620e6c1ce8e832a46392c75988e71bf903ce63f8e8316d2368c156839b071e0e741cc83031d1e0bb41288ddd04a6091c4148e991d8a39d467a82ab29ee0e8c1d2825f04ba20444138287051203dc07986670cc64cfa181cc7f1d0637f40778c7505520b7c765865f18fe3a0c129824704a220a47628e750606377263acdfd18fe3a0c1cd81a1035209444148e990306377415a817116f12da663a8b6929d23a0a5b4ce991bfa0e6c0d081a9073e09444148b691bb931d663a8c7f1d0620a612388291d3131fe75c82531d8a550474c4c759d1e0e6c1ce839f073231d463f832717bd55061cd839d1c9655047598ecb220a37f2aefc44b1bb92da60c1817116d156962bb85a88ad7562c3a44049809215aa75ec1cf2bbd385e70b8ebc891b03c424f865d09194b4e2b18b9a91d315441108faf287e461a417c32505061acc384882f11d24b4a417c82f10765692980d349260256ba449c89f112518ae1cf862b0ef905860b0966cad07029c2225681881659cab3fc2490c6959f62b0860cacf723b4a56567782c6507424c9676acf3058cb3bc72306d94d661a49358aceb14cc2a286a2ace7159c1e556718ab61a8ab37c34904fd59b60ae802e804f009c2a4566b835a12fab34c1a709e9599e38b84f4a83b058ca0e56658e361c7c2a456638bf23b1ab30c4b509b6411c29e8494acbf099c68346438c861df2b2ec50b0a0e026c2ec8438acb7173c5c788b09b67087c6d9565985a24122243c5070a12197424343d18a1614241e8414b80aa0f7a04cc80d013208e40a58518851719a41455657881255b2b2ac7f31f5d594e43287fd1f5d516e99a945b096521f639685530bf90346068887caca30104030808cac9f1a5434d8e7aac9b0e74360877ca8371804a0d4059815a0162b23c06d2c8d16d62da85af0a91592e35f86feac9346748d283ff1ed14e8e7a493a32231591e2c683f6ac8b14d429685c0953f19d41504a13953e2a8456686891425) (ReplayFast.packedGroup 6 0xf143108466aa2f150c29886a307860f1ca55802d078207140c4924d030a284c0ab82a72a2b094417354f387fa008c00d8657011a53caa37c15928dd53ce1e083c329d349247cd949987fe48c2a31c3c1078a19444834dfd9bfa25baa23c3c3078a183c30a846715094fa61e083c5120d37f69af81591532055c51e81a702862a6c9f48a57127a1e4c0e18711288e37f4542544787860f14233862d0c42277c3568a9ca7d309f454e935f034e24f454d8157147a056454c83c3078a11c435693e8a8670f0c1e280cd019e50ca3a8c0db0ea12a5e51094ab152d50ce54293e98ea2277a9afc1c503094b9e921940724e94b7e33b8494a54b17e4735511b838a5272889d1132235330e1c18b9c97532e745d48cc298e30714638522b86ee51ca8ebd1d7059a41d28ebd1d7209e0adc81e51d7856a0b3c87844e58efa139487551cb8e861cf43be51bd89fe241a8ddc5890d96394a8dcc33d27291cce1bb8732a3270f3427d89068bb7176c2ee877ca1cb541ca314f6d9872309c1bb8c649d8b2f246a78d8b278a364a759c69f0ad93a06337849a9ccf576488d854d223135d634a869b0a91034e1cf80d3015606d2690c3851a4135b63cc922a8a4f149c1464ca7a0960ad487648c79cce0b8243fcae906522b92431cc3506523042409c34f2ac608e2402c7452cf91ed61e6804f07951e9e11d82748f470524762468d8656329a242c1c10a2d120e09490e482631b2c098411389b6561a056c1c92c21026616f82dd25b5024e089809310c6026404980811d0e46fc22591bb015a46f426d90e904bf03fc26d95b31ee212e429e8d6c815b00cc049825f238246fc22591bb08ee0efc3d191b900aa120c8a890692c0202b48c981d1012a1e9c00892a510ca1a32056c5e9015a099c73291db23a1120e049825f23821e8c8dc91bf089646ec24191930bd202b49648e6523b611548e8825b1009120e049825f2382086c0e781130f4646e401983fd012a1214a8b8055077e1e9428c848329d91e8e2078112890b014c10d8577077e00cc7fc9514876b01542ba83bf006615340e880950b9e1fbc3f0885d0f5a11f4a76425f8846044a04cc093237e066c08980811d0e112c8dd87b5003a00848ed825f22a201840368f6d237202641dd8471084647042a685750f46121440990e3288e474413f9193038e0ed40e885cf26d21f84a4c84fa84bf024c08983fd089646ec43f91b90826104422d8f6d238211c4019854d0c62097a43fc1f50f6a067c0ce811307aa10940374863884a3db23dac0930f6a3db421281128fe3091c13a47b58126112c8dd87f108e2116c8dc805508ba1154019819f02260ff44318e1d10ca1ed43e1887f07fa231c8d683b104fd231e10b808290ff07d412d82750952084c12390e290c7024c22591bb0fe211c422d91b900aa115408983fd22a221fc103820d288e15bc409886307c121fe04987f108e2454443f819d041609fc2c583b1063121fe049844b2376116c8dc84550226511c409886321de108c8e047f18226024c04c840f2371097e2bb80530436097646385a88133024c22591bb022611a496491930b9e02540e88657238215343188033036e0ff474083bb0aea01543f8821b25ce16a412e825f11821e9428c809929da43bc08e887e8fe3024c32b91c10a9a044c2ba863107fa1fc446085a9044604f48d647f1901a1e94346d43321dd1216b29965521de2034a1941138126112c8dd91cb0d1a121405380ab01023a1c08993e88d1b15dc2ba915123ae46e2089c0330126112c8dd8485014e02ac00e91cb0a9a0204743811309921b3c02891ad0446244c8dc845b07e9044e04991bf2396153422591bb090a02b48c981d10b9e009400e84a70d1a46e41dd94ed0226219442e821b102a1fbc8a8865b288e3dc46ba468d8126112caa791ba890b472c2a6809301023a1c8df844b2376476c24291510aee1a347b6803300a6086c3f884a71d6646e4089c3ff022653b2759d1db08b612eca84846b0cb21df23f8c0811d0e1fc41ff91b908b654cc32c846a8fe31324367935e8d1b11b4049844b237646fc8e5848522a253a48c985cf012a15dc0e791db0a9a0204743845508ba116c8dc83bb00b63acc8de92df0d1a0f9425384750c6219643be94ef238a19743f888cd10fa46c2a77c6e509911a362258093237646fc2429151239653a48c985cf0a9a217c466868d0ba93ace1dd84db208e14f4834803929de21947598010a9df0f942538494a5bf024c22591bb08be020474392dea9d3476c0408e870bd24b241ee8e6508aa117c8dc91d104b620149f4d2df1ed9201687788051f814b7e09d93e89aeb52ac10344858126112c8dd91bf23b60204743848526d2196423a4485a396024c22591bb23ae46e40fa8485102620343f987a31eda594487193d520d20b2c8d84d6d9cca06d23d1c8630aea0eec2a68093237e112c8dd803300aa43bca76845501a24b24221919309b6074404a92df237a120c3d6448583ea112c04991bb237e476ca23820b0412502c026801f1eda50cc24291930bd239948e844858126112c8dd91d72372472c87788650ffa217401983ff0aea0eec0eb854d237e074404a85cf1f5e1e8c3f790e30cb635b4a4c849b237a52ac24184851ae9526632d83c509b610ec8de85490cba15a48e24d6d8886136c8de94ab0906))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca24c9d53b20da02f4a508a09139a39e413e8a0c927f27344fb81f71325245e07a8939034e06940a18897153624f4a19878b037a4c7405e92ad06ea0de403880e3217628023eec78919e51c361e083c52475048e44b83c3078e276a07ac8970e1a03d4558878b1286070428d88b310ae297433389b081eb28dc3868a5d02a21c442838393112e070c9da88a71166227442b940f216210cc4f0887b2a4611a406387b101ea199c4d540f58e2205449da88a7113a135407a88ad253a22ac476889707720f0c1e392d108fe1324ae594ab2b82245c50d893f13a21f742cb859d0f721f8403a812293c3225c54292d113c128de3868a5d128e28dc2348a812a82225c3c683c3078e1324a558a290652530c03d89b8946f2a3c43c827913d1279623c92e493c3570454349db8d621acc54b494f8c2a185c543887b13a11c3644b870d153a2aec55992d111772aa444fc4c308e91c364e2894f10f655941c988970e1a141c38889db2bbe2a6cad0875f1176235c44f95b112122a042618aa693b71c44283887b2aca0e4c44b8513115e276c45c861713be11d496884c313c1276e35886b313a21ab449f470d8726225c1e083c3078a0f1c54c8ab113ca25fc4a185050a2603342eb8617038239e445388ad1cd64c8445a929d0896098c38680e9245a0ed491c49c588aa11c24bfc3c3078e1ac43598aa4929f55941c98897150a2a3c5488a890a0a4b443888a870a261acc45788b90c2e54ec4ed489780520f0400d894f138a225c4bf80c50a0627be05e9012912f253c44b8abd0382145445688d72a7627bc4e28acd0f0a534c5628a5d129e225c55e81c10a2a27145668785115223441e283c70e662934a0e815709f24d7a4e2d53b13de253c44b8abd0382145445688d7253a229c43b83c5258602f44bf9331156a42e45498a3701c61e4c3dc94d3158a11a4541807b138928de4a78897157a070413e8ac5146e39aa961c94f2a7627bc0668abd0382523c28a4897929e225c56292c304f227ba961c897158a2af40e08515115a4a74453887707820f0c1e280cd01d2039c225922d2886195c549923d08d20ffc54144ed878a0f1c27a85d509d9225e55e878f146e070428a88ad253a4b0c4f7887b1526225c22594bca5872e5c2fb878f03821454456929d07820f0c1e28e79019a50dc22580e9112e48b48779187a586461ab46c3b903825202ac2c5a5065656123e3c3c3078a0f1c3b5876d0f8d508e1fe802300363cb4a91819f035a09f4071808d28464bfab45c0c701cd386e0e18e1aad131e2c9c647cb87860f1c35887caad0f0a4417055df87860f1c35886b32bbd550606780cd2a815a1613e860c950f0f0c1e38a1f29562a1a49fc3c3078e24fab3ec3ff245d1f2e35987ca93a30f0c1e389d1295627824b0c3c3078e1ac43598960acdb0da41b5819b0ec24c52a23c27d288d2a9655294ab14495626ac488a8a9cf0c8ca73566b8e321d2ab33c32d1cd958c61c18e30ac3f00a400d80c49c5319a4714561d8f2218f2ad0c6150c2e5506547887b13d153ce522947d838a4f22a23c37701c54cde05e89469d9702f473c48d9885a236241ec83d20e539860d5877c90471b0418b428b85da0a2c41192b3134938a607d8825869e0a3441282029987055c1b44ba981e207a2247c5090a0e123a53bc01110de10e2537c1cd0076025c99b4a638ca2183252ec27d01c5295e6618ba894a7109c2df4a5185220c5c18a876b1cc128de30b8615152621ec4f74a33834e511a4fec503120d27663ce80e2934b15ecad0496b8ed61d223eec7930d5e1dac36b867f27051f2e51994ab15551f1eb35846681c754ec13f87c714ee038c4d287cb14a6548c0d3819f0fba24e61e283c72ccd1f2e49c8a63038254ec4ec87cb1d9629723e5c7c714ee07041e283c7283a418c38b896b14ae02f4a5e8a37028e1f1c53b87cb253a4c6c456880f1c52145c4fe8a6f0d3a4e0a4d2d46301c724e4014801b018a0f143e38a7726622974058953b13b2298c0e08ecb14a6038c2348a5081c754ec4ec80cd14c6070428a88ad253a26940714ecbaa8242e2533c1c101cd1f1e53385ed14c61e14a9d89d928fa298c3c2953b13b224e406681c10a3622b494e87c71d9625ac39384f9038a587aa3ed3e90162595c49c4a67ac3a299c765896b2a762764b18946f14ba51f445388772172294c23494f2ac631c9cb1884cb09f151f6a3e8a62acaf0334b29c1c1291e146ab18ca630f0a3b2c4b58a5d02b258c428d88a910e2594cb2ac0b108a5594e765848112d558c65318785036e144c454887108a602c4b0fcecb12d605640c1561d94c654ec4ec861719a5513e0de878527c6513c28d4ecb8e4e3b2c32881f89d97298c0de878502ce1c9c01483c100360f141e38939018a241c28d84ff1152507498d8ecb146d580615d9074aa8b55140c155fb861a0832af1c1c9067a0edaaedd5db0442578aaefca2929562a9aaecc5ed0c7524fe49694ab127d567e0cd9314aadb1e2c2895565aaca2af43c78ac4aacb1e243c58abaaac70704735554582ae0a9a4b8c1c7076d25864b094ab12e102461e283c701213b2e05e8ecaaa8321dc4538514aa7709e4a9954f3a9e629424d2c07b1349047608e847d096154ce43d8470a83302f4810487b8c5a54ca1ebc3d710f65062a99c3c3078a036c23355238786) (ReplayFast.packedGroup 6 0xed429fc09108d20f0c01683c7099252acae18a5c8727548c0d686210a2200b444b83c3078e1abc35885ad097e28fa0fcc5310a861aa483680e30cfe225c3c5802d07860f1c36d8329066607e450b94ab099107e69db899881eb024401688970a8614c407a878b0a2622ac47681f914760e4c27d84f914ba1c641da867f0d52536450f83b78d660ca436d43b58f2e1c649c04393912e048c2a1853107820e4c351951915290e4e0168a3b01221e5c38c86090e9907e621681f9144a225c04895c114b907e6016842d148202440918897072613ec0fc84f88727225c3c58513115a4a744a1802d148213344ba80bd297907e638c897f29b229742e48a0481eb2ac42168a8e812300b41e283c701222924a0e80f5113e57fa07ac0911176024455d956501ea048c0168a49112e07e428988ab111a12820fcc6b1078e0f14a0e8ab30d0a1a245648a0d0e325254a6c8281145a04844f2889b112220dc45382ff276a145c18f80e3036e0eda07ac091078e0f140168a49283a25f401483c1003613ec06289ef1295024601683c5078e024407a84fb283a258c52281f92a6627520fcc897005a185c61e85a1133903d61e283c101ea048c01680290a7e0f0c1e39331072611c443d81f9048a291452089d508ea24c473c85d7084a112c91c919f1f2e48b423f83b483f303d4238887b03f214c413f94950e321e644b890350e910e4e1e280f5266207e444b83930c76334c9d686150b4226a231dc3c1078a2a3c558842d247d0e4e44b8789005a21ec1c98cd30c7629144f488d314224c841169339128d0e4e43d88972b42185c9d685a1131507e607a8091005a17b4125839309f628445228cd30c2e18540fc439387860f141e3941d127229140d38cd30c1e18542338a3a83f328ec43d89d481eb048c44b85430a620f0435181f901ea1a142fc925281eb024401683c5078e293ca0e84f88123048c44b85430a62024435181f9072600b452780f5099b055c9af40f5878a0f04399409181ea23641258091122e1332048c5310e324e749aa819b1232038c0488123112e25fc48e874b0ec624043e5491d812214c438c939d26aa066c48c80e3112e150c1e086a9206a57c4512832923dd245e29880f50e322364125939d26aa066c48c80e3142217b4091889708f2245a48cc799076e40d43a5491787860f1c48b95a1154e25e4a5581bb14520ca4ad549179cda334c194894e92032ac4736831f065253ac51248d981ea0f041e289070052006c1248a11018903d6048802d148203d42668123005a024452083c3078e11e451f945119bd03d62f680f5099b0f041e3924281eb048c44b8789005a0f041e284790f8e0e54359923b0a0e13342168a3b10f603d44ea47cb940a172455847c787860f1c51f94ab142d1726197942687271a14ab94123912e048c54e878907262a840168a3d0b921f1ca4689de8f8f2a6c28989192d1a24f22e4c12307262a841e383c5005a28f4a0e83c112de2a6c27d81bd0b921cceb0f89068b932a742f6824b1cd628cc9aa4123805a28f41c98aa10e320f1c1e2941d0a8614c43cb8a5d0c124e0c3a6867f0d5213ec44b878d005a28f438c812329b22a6c51093b5065217222e2c3331cd90e4e0168a3d112e1e0439385c5078e0f14a0e8a990e0e141c0918a9b09f237f4b4488a71152227446888d929062a141c1887b01c6277c1cb8393116917161e383c5283a1c9c1e085ed09f2241c6fe80290036547a1c9c61704fa2a7207ac6170b8900b607a85430a621a8c48b8393112e1e043e387cb142600b42f685f90e5a2a74948827d127a038c87b827913bd00b654d896f069a150c01680290a7e0f04399953b01c609146fe84f909da1d8448e8e632422469c19b834f054e470a399c73326ee4ed23e5ca9b0e120f0448092530f961cba480c3c10bf22a74a2392128f97240c48e88af276a038a3e3c89707261f1c48080e32a760d340168543054e1a1429880f50d46255c3e549018d1e577c480495787820f1448e9515127d24063c0868f28e228a448083292cf51f2e07a87c70726225c34285430a621a8c3e5493fa4a649042259018923b14c429f96848f97008c29c820f07820f1c909917b06f624fa3e3c91d0f8e51bc3e547c7923a0f0c1e394ab0726225c342878101ea00b428184ed0f8e038c3479471154e240447694a9066626e23e3c7610f8d24761c988970d0a150c29880f50d460f0492680f509f11f2e48b8897072625e44b7868f2a76256c071827d12fa255ca25891c8f8f04a42db833d28fd1a3e38481c324550e4e07a8ac101ea245c4c1889715420e4c55c92d1155613e4a8b4393912e1e2c28280f5122e260c4ae87cb07261a3c54a8513114e22d430d953b13e51a3e07a89171306225c560878b0a0a0f141e3868f12ba1f2c1c9887b0f8e27cc28988a7099222d42348617159125761e283c70e021c443478ab892530dd41d6491781ea059c29880290a7e006c0628a6301ea059c28193e881eb03d41e39063112e245c4bc896f123a1e2c0e0851b1166215c49447bd8f7a020a494c96112522574a13833112ad24a683680e30cce255a48bc91701c60dd401480f500360f1c83180c5112e24a44a3885906662482494c3c1017a401a48bc917005203d400d83c720c6031449c8143112e150c298906d0d52264c4a3892906f2)) (q (ReplayFast.packedGroup 6 0x9d2386c34906861a9a35dc78d298519f639b87530e6918ee3b587632b3e0db2091c123297d16d625a85d08a87185407c45398dca1bbc3be45318ba246ec94144f38c460e221e2c2d1116200f4ab041b38d7a163a0b5c01b078a05ac29b85450a2206cc3cd86212c8219cc33a86bb0cfa14bc98c81f12cca13e20f8c19f2c1505ae1e2862101b6036406a8511098a11a423181f10682081c1a48347063e1b3c0b58349068e0d0418f86f709e639b46628c2b164e34ec6428cf90382539ca59851489e7335c6b88c3f1a0a35dc647812103ee1ae4a73917b106a11dc44c84b082d7081c02484cd286253f41e683cb2ce64a1c00b854b009e0a8c9b1816b09db335c7368cc483e3067c0d381f12862060a266c043011907c60cf81a703e2023401f8182878f1e1c47083a883e31e6c1a0820706920d1c18f81b3035a067c0d386eb0dee1bf42c78651078e13340c286eb0efa174c0f884f8899b006c37581b3033e069c995818304a206320f8c01b0dd61df497b9665153e063408381f1005d0f1e0ea81db27ae27ec7368a06878b1314310879b01b60d0406c820701aa06cc28883c708d2118c22f8657078a1334375877d0b1e4bec96f871d003619442769581018a011c128818d0a9113b627f9193120e0f2c02792e72052112c93244cd8b5a1b9c1da43c58c421e6c0d98511078a006c1a086210cae117c2318469078e036c06c820701aa1dac2c784cd0e261bdc27d84ed00324f043a7416b82d63b2476c88e91226086c86844ed818a19448c944cd8a2206cc1a083470f36188454f865708be11a41e380db01b2081c06a81ad034e0f0c99d8651099a590435544cd80364cec1a48347063e04fc1e592df020e00bc27684f3099a2dec6648ccd19aa513c66544f399c23004277d6212ba6086c8bd44ed89fe241c906804523ad133652b8858894b006c38e87210b6911ce2bd8ebc88d70df466a43c78036117c1e183c708d61dac38f871b0b6a0d040d384c707724d8c00b9521079a006c281862101b6036410384630b1e506c483446b88be0f1c0d384f287af06f40dd81b916610f1e310879b0366144438b83c58dd61df21b8c1db03b21c8c1b843c3ab0207540ec83c18ca209621dcc4f509de1c5c281435186a20e041bf8bcc86a333941c18b8085ff31245ac8c2f278a313a07cc7911219038e2ac860c80533e241ff920e8037038c07c801b0c6211cc0148531078214e426385bf13722a0450485a3068e47c20a6c34912e103e60718a9b055211cc01485430a620f041e283c7029a043c4bc84c5154e03e409f91f50d564cc4558847923d9053623983c101f204fc83c40f987862a0400d863108e614c41e08539137216fc2d1846b10f64ee48f887c71f39038e39784cc80470ffc8f4401b8786006c011808d01c603e42528539041a00a41e0814d0dee3e8401486fd07820f1c7cc8f9d1eba08547a4825104a63c647c48f9f220a3cc20a6c0f90036008c04684ec81c703e4011801b0786023401489b90e5e038c1a484ec81f3129401484c5098e18ec4de8999135a26ac4dc81210d7214241ca89a7122a11cc1dc83c5078e24841eb807900ea07044d4887b2a46262c06381a70a2a22ac45388a9112a20c43d888d1096612c44f282ff060203e42bd847b1362507427a8939133a1c044e48351029a1e14a6887ad25c618643f0463b8052131c01184a50a72083438687330c761f1e01485310782006c1e383470dee1bf40f990fc8e6729ec03d893c8c7700a4263863b15022764397c4731cd918ee03d863b03ee54ec492470d943601ec496463b88e60f048af45c9a2ee0ffc8b744ed88e60f047bd44a580524f6ca9d93b888e7133427683a104fe13b425283fd10f611ca29fc6b913c913b601484cd094a09e49dc93db09da1e4cac988b310ae508a276c4cd13720c9c51444cd93b200a2252c0290046006c1e1808d134e2a044ec8029063e0cb419389ff14364dec094829126ce28e49d8896c8787131c01443938f2a56a20fcc19d2629048e94f87b881eb1b0418d40918d120cbcacb402d8e0a1c0c3f740298052048c01688970a8614c41e083c5078e0244351870d09f2507452786852481024609185310a8603d43548091005a225c1da8a4513f2297434485c91c361acc3e340f5805a024401480f5112e0ed4522853f2ada28ec453887704f2510c4ea40f580521c3433f82a90e4e00a4091802d112e0f041e283c72472482407a900f03f255b4455888d094a03c40b880390716557c42341f9805a0f141e38a45283a53cc27d40f5805202440168897078a0f1c058844f10ea21cc3e988ad2ada2914a0e84fb14ba52344a390af13d100a601683c5078e00a4a0e8a4503f214fc51d83c7078a5074016906312c6225c3c58513115a4a7407a80bd126107e644b802d078e0f14014941d148a1e2c28988ad253a22a4468809102460f0c2768a4f0ed61c04342872f2b96112c2348a3b01eb52f44984029812203d4a91819f034e031c234802d112e150c29881f9148a251c1c98719005213eca4a8a5d0f1a4e0c3549035276e56d451480710652530a014c0290782006c2668979018a4cdc80943938246225c2a1853107821a8c27c9519158107e604880f52a46069c014801b03f213e4a31935f018907e644b878b0a2622ac47680912a46069c234839303f2) (q (ReplayFast.packedGroup 6 0x453c14181e30c2e0be41d082f70a3d0be600283c314ca0bbe8368a0a83c7076c0eb82f3229e0a0c0f1835906ae03ac40f88a30a0a0e5c47085d904ca207417c81990f16225c177827d22ba21d44fd42f9903a206c0cc82f90ebd176640f88a3000a03ac06685d90bda1824735894891c34e8440f42f3903e23849d082f291c303ac0fb827d12a626ec48f814711771e3c98e48a3838206f448d48978f261e2c3c78a650f3a2b0a40fc7ad144e25dc40f958101d6075c7f781f71369207e05e89448f5b23641ae41e386ba09f407581e3136a26ec48f8619a6722074457934883c70d740ed81d9000a4e7430c8a4312ee078c397c37920da281a0f1c1d703b2078c8a0461986ba076c0ec8005273a03ac30c8a47125e185c3c793392642234caec85d88c33001407581db03ae07643ce906d11b208cc44b861903ee0a0c89e461983b228bc30c8a2b0b42466a30cc95f06f227d22ecc1d503b20b8a2bcc6171cd50d76075825b078609fa179c0eb03ee268215dc5090a0e2a8a015c35b0af20d72002c5d90576001432881d503b2096401582f3157d00ae058802b05e70bcc9d042bb857607540ec8a730bb2194412c8a610f0a0bc22ecc2bb0a3f03ac12d827e89b304a418e42f38f26070c07580b105e60ddca2a892e85e703aca2a895085e303ac0589657126900ae0758a4328922512002c2bb03b607641b8836b06d21eb43808143000a29cc4e38a31156e0c9c01584d71146215c97f8abe805707640ea802b04b2076c0ec836902ae5602015c005138e1eb451881db03b20da40ab898101d607dc0eb825500560bc47f7402b800a271c3d68a3103b607641b481571302095407581f703ae00ac1788fe8805700140ed81d906d2055c4c089c70f5a28c412a80eb03ee075c2ec809b00560bc44788fea85e302f44a8402b83aa075c7ed8171207500160ed81d906d2055c3d682bb01d60bcc45d88e103ee1cbc4b382f1000a09540ed81d906d2055c1b8850103b607540eb81d922aa451c86988e90b9e026c2909058800b006c1c080eb06e207dc2a285330a8214ec12a802706e20d342a281db005607540eb81d9230a433c8a291530aaa173c002849b23050bc600d82bb03b607641b4815705e622ec3d688e10e5e03ac1b881f702860dac380834d0a8a075429985410a76096401381db03aa075c0ec82f112023f6a178c967070203ac4b981db03ae076448a8917007624348a29153012a4d3c28f8619225a0bc426c88fd103e228a486c1d703b2080c4869142922f07540eb81d92186080c8674915921a20343f985330a82075c48a8e451d5e45da48ac1d503ae432a486c019257d1cbe39782f292033fac7f48ff50bb2026c478c5211f8523a61b881db03aa075c0ec90d722b2452c47491850bb2026c290905c8e5f0e0c1c2872e91d3006c2a285330a8214ec013472f857627ec0ed81d50e5e0b82002c669000a44b2470ca190706257a45dc9a10706254a179c2bb01d60bcc45d81f711c10bce0ed81d906d2055c1b587010f5a0dc40ea8a1914460bcc4af48e183b607641b4815706d61c041b881d5134226bc4a982f3837638c417994349177075c8b4837103b607641b481570a01226e141914e8f5b076c0eb81d906d60da43b593b285e717b47eb42bb84fa1514299879d05e6236411986a50576271c4e0898f0d0e226c3d642bb8a66151435281db03aa225c15d8acb2c462b1a44bc897124d0aee07581db03aa075c8eb95f70d0e0aec45d8a2e912f03ac5058897141d23660ed81d7237122ee0fb90c88af308c42bc489b83b607641bd83851336330c4a94897902e27d20f1c9b501d6076c0eb81f72372289a075c0eb03c609e423848938b4218f2179c1db03aa0d0c83682f291230ce40ed81d7272921ee4c7832713e921d61a38a6a90e7051c98e4847819e530a41ac1c31cd51f860df95ae8f97515c47847c7abb65774787472f8e5e0b9a3d8c1ad04e91cd62f6825883c7036c31681e2868b224c48440eb81d6279a17bc60905c7560412c40eb81d625641a282e313ae07540ec879305ee27c4399860913a61cd412c42f785c6275c3c980eb12b206ec0ed81d907061ec44e9837106d6278c3808e31286a02c42f682f68f630b8c4eb80eb12b206ec3d88735816256e2075c73513a60b8c4eb8923037e279c3d880b105c6275c0df87930a3622b494e834503aa075c73680eb130e0c7c32b90c68f630d1417189d705ee17b430489f106ee1c24a1a473583b60764661434584fe0b8e0ed81d705c646e44e742e38f3a07241a2898713da0b8c19586ab13d608ccb0c46ab8f3e4c521a2c34313960d1413e89ea868b1aac4e989ed0506261c17181db0c62168411991b485c71cd435589d30a8a076c29982e3068a272c13e89eb130e1e7419e89ed0466273c2d082830d5247721a2c34305c71aac4e981db03aa1ec44e582e320da27c41be8959068a59d23d8c6ab13a60de41bd895912e227c239ac1db03aa19fc39a928b05c6272a39ac7350686272a39ac79d13ba1a244f646ab83b60764355836903360dac3b0834326291aae0ed81d9198625642a2853313964e741b4836b13e2066c3b08385262a1cd435587ad83b6075483a910e8e6f45b488782131f291cd64e58687069227b21b8c16306e11cce0ed81d927391cbe29985452cea0d1c35547218c4e) (ReplayFast.packedGroup 6 0x1cbe01a80828b0b1614b1342f5a54e07ec28c825b05e90d161a2853e8037006c6ba46b78036562a35ac01b28d115ae00d856a8cc7006cb32416180360582079c01b01e5176600d8cac8ba7006caaa45b78036580a2d8c01b2c6d152600d96388a8b006cb274541803616c228fc01b265912ae00d8e7a8927006ca5843eb80364d421e1c01b272d0eae00d932a8317006c0c5435d80364c621acc01b25350d5e00d9298805f006c01743558036152217ec44b22e10bee2d0849285f343747ab8f4085ef06a473041df837a077a178c1bf075d0bbe0de880e8577185cb0e42618d665612119c3a114ad08c60e19300845f15446d9414d829a3d620b7c6770ba502b619e80ac82bb04b40b7408782ba021a05bc409016d078e00d825b01d64eea0b9c32502e507860e092ac83bf1e14a1741998cde12aa0c3c3952255053610e916082330dcc5dc402181b20faa00cc78d24e100160cc8005029a182408c894504fa29840df80eb019a26d40ea81d904b202c401080e721ee1f2494e87572642214c47e83a703ee195c00c4119800a05343cb81e30c124c3c0ea81d904b202c413e8021030e04649d08934823307540ec814d000a182412c827d0332008407581db03ae07049d08119134204c411881f71431061e0758a5b12821e4c87b414d829a00140f1851f12e2066401080eb03b6075c4dd83431416061c0ef8a2a830f236428f414d8a3e236400281e30a3e25c40a68997069200840ea81d7046604fcae8414d83c6001428f879903c2061c2db80eb000a078c117898f102e0534507422f8332008407581db03ae0a0ca3b914f107e07dc45793491369061e0f180050a3e071c3cc818712e2066401080eb03b6075c4d7834303ee226c50141e18332078c002851f12e2008407581db03ae247c1a188d9124e24ac0efc1f7113506660ed81d9000a4e744978021033209f451a899b037e0784117929d1496214c19983aa833307640ed8005273a077c05880eb125e03340108a47120a06620efc1db03b200149ce892f004203ac0ea82590bda182452386172c3606660cc8a348397112c8cf418fa386009e0498ffc8043001407581db03aa07640c781cb004e00840ef81bf06e6182412c898f016242bc94e885305c20c7c1a383af0f1a27020efc02103be268208cca6114b2394452a4021804e077c002818f01d607540ec8021023228640fb860904b22984118c0b101d603340e080e705e21f243ab932111f9046608c818f000a15140ed853303ae0ce409493db063a1dac35493828233077c010811901d6072c0ed81d7046207dc9ca8a188463076c0eb81d9227e0d3c8a6411983b607540eb831f272a286419182e113f500860e581db03ae0dcc08c831f272a0c7c0ed81d505c221ea00cc31f000a1e5c0f180eb03b600840ea81d700323cfc328808d261e11a49ca8a2310f2287208cc02701d6063c0ea81d902324bfc42a87d1215e02c41e04119804e03ac002818f03aa076408c8a2703ee182412c80b1215e06fc3e4929d2642214c47e8757075d04660c781cb06e6009c002879703c61824987811902a22aba08cc1db03ae04c415d81bf01d60334002839703aa076430482590162281c60281db03ae046419c8314804f006c0ef81cb000a063c3cb81e301d6151429985410a7624d41b989270c124c3c0138941123e08c40fb8891125508c60ed853303ae0064130834f22a610b48a882311275098629981d703b200648a2842d1276450c118c4692571072e0ef81db03b200149ce81cb149624bc0c78a35045f00140ed81d9273a078494e8853133608bc97f8a42845f076c0eb831f064e208c50a41cb83b60764002939d125e077c51a81bf031e072c4cd8333075e21543e881e183b2001407581d50c12096405890ae83bf09f40c741cb800a076c0ec939d0f16290a0c7c51f031e066607581db03b200149ce892f148e266c46c8a15102e1e74525418f800a078c28f87990b6e147c177818f1376066446c8a2a833303ac0ed81d503ae0a0c0fb90c5059641420c7c51f000a078c4b882ef01d6076c0ea81d70a76063c48f88d912560a0c0fb90c5059a456c98982f722ad063e07581e3000a147c0e38799030e0bbc0c788d914461ab4513418f803603ac06685450a7614cc2a08027000a078c4b8831f050609840c78199135e1ab44da4199850603ac1cb81db03aa072c0eb81d903ee4284727913d218a454c40c881d046208bc1a981e103be0ef4418819905fa047c08d86b70d6a4d120c7c0eb019a00140f18971063e063c17c81f7214220cc17d42f98f3a2702130c0eb0c2e0e5c3c486b304c20d5417c88bd031e20dc7e6435581d6141c40b89ae84c303ac388835504c226ba17cc6b30f1203ac0668617072e076c45e88b50fa6234ca69809301cd0bbe07589271416147c4c788d913ea205c3ce8a0e85c7205c50741e383b60764002939d03c60d741718a430e5e25da171c2e306ba0f0c0f181db03b200149ce8a4712f60de417742f78b421e744a642e383aa076445182e301d6185c2f68e6a85e721543e890ae83c71eb440f81e305e64e8450c42f383b60764002939d142a257c0a3827d125622ec51541e3903e228c0ed81d9000a4e7407581d503ae078c9d08a3504fa24bc523899b0cc607dc96282212191078e00280eb03b607540eb81d905e6)))) (q (q (ReplayFast.packedGroup 6 0x276619c941293af1bb410649d5837a06e457a49d3a01a40541ff8f1893a3041c01749cf892213e24e6c71d06a9272e74786c706a927260e088970eb2172a4e3d033010526f65e58d8d278a36524ddc01b0ec9245e36a8916935714d44d549b98ce626d607f93629363426c79883ff212926be36486c506a918ae3ca825b01d61b9c315801a935b17941f149ab8a7a1b324d4c939020d269e37586fb07c52686002835d1301267649582e4933736a408b4999a49e4a247cf49978a921bfa4c9c029240d263e2c7835c931726043b58392930f162cafd4983877213ea4c0c69d12ff1e543a44359841a17641ac81b492fb1dac3b086fe92f706040bf81b492f3131c36649778b5a4bdc27c4975838a4aea4b9d1e705a241da14ec29d06a925be2a483aa92db1cfc48d496788ce11c209cc91b06a904ce09c813312451b4e09c81330369135609a813b036912be164910e895b17640da41939156229c44a889d095a12bc3ac819309a9155e2ab803d0da5258e15482a28fdf171c3f7496186c209624afc6750545257627482f686cf0d9c122495b8e2e0592252c39b094a0f8a4acc15b005d1a0629286810b4d255e055844692a7067ca144951873a04a40da494f8c6a561a45dd601117641024a6c43b0e3e59a4233494b86724d9a0fcc29103f1252689283332649078e0f18274928f01a403281b48e5f015411183ff0e5d251637b852b0d51250e9ca8941a5d612623bec2bd1ba119b6351893d0cd619b43be493dac1a1a8a49dc55503c923c660a8bf3141e0ca45fb41a3834623c22c2c1a30b09190e0d186428a73068c29c493983462a7a069c1a301a524d60d190e48bb7068c2ed44e583461392498c1a321d524be0d1911a925b068c8e546e983461ba2028c1a300a124ae0d18e8284bf068c12f462b834618aa493c1a32b651b0e0d186c2924b068c75645bb834616ea491c1a32a0d19ce0d186729237068cb20491183464f9a47fc1a32c99223e0d18ec2910f068c81c477d83464d022d6c1a30b5919d60d186748edf068ca4e40ff834603fa3b3c1a326ad1d5e0d188fe8ddb068c9b44511834624421d5c1a3075514360d186ec8843068c97d43e383461df20dac1a303690bd60ac84f728a5068e0d1842507c506c629b852f0b7d068e2868e590362385c4478deb0842068c17a8511124638d411090490ff61f0479680828363108c0d8449d8fea1ea475f425784ce096211ec52f0b7906c632b8daa8347068c9ba41ab866649ba0d1c257093a1d5c24e81b11baa37ac17a81a303560b7c826823d0306378474e87671b6d127612b849c8ecf086c0b88b4c84af095c286cdf11c2d12760228e1f0ede1d9c3a48dcd1c2d06c612881b105be385c3b78767034606ac286818304a612723bac4230b851d5e0d181ab0306385c3b787670a1a12720d8c55f1c2e1dbc3b381a3035614340f98013002e0114129824703060dbc0d886f5093906c60d8940904f24e1a0d8c1a30356060c70b876f0ece143424e81b10eea376418e834b04fa16f428ec5370d510feea0a968885eb1474813875707f60bd415482cb0dee249c2b38e9c8a3b1d5c28e83fb05ea38ac37b90350ace38d23abc51d0eae392475382cb1c491d5e28e87571c5e0b446fd47578a3a0b341678df28a3b147417a82a9268e3a1a28ec76f0356091c1b7851d05524d1c76782a90ad21d5a28ec2a9268e14741678e9c8a3b0aa49a38e0087f724941fd8e971d1a0b3c6fc450f925e07ca1fdc50f124a0bd473e867105521dd40d8891b047a07d418d82a10ede06ac7d442f585ea0ad481342f58502074c49282a90ede06ac6fd80ef057a3a3470c836d1d4e221c76a8ea31b6219a401a83fb1bd608f476a8db100a6086c28e8e17110e3a8c1df86f72736151ca7883fd0a7a3a9404187bb1ff20bd473943fb910e15a43ba86f503e6004c1fd84232b95249649282af055637ea492c2a9124a24ac2af81f3002e24b43b781ab048e0dbc6ec8e7f058237da496c92d05920b0c6fd492f8026082a496ce2505823a9a495c9251baa0b24160892b047a3a9a495c9251baa0b041648ea7124a375415782c1055207d418f8e7f0eea06c418d876f035619c47d482a0924f1aa43388e7e924b0c7c28749239c0200d46db450f8a1e382c6fc82bf1bf5143e7168df3058238ba1fdc50f0a2216041fd49218b0616fa31dc63b177d247e1998d0e923b195c9c3491b8362068c379939b0852050248cc32d189120062b187688843014c02a84208fc7126c33787130e951ae618d831d06720a921fbc3cd0796004c29583f689531ae4a358319096619a440084a88c9f087c10e8faa8c7755d45d543198d724b920fcc3370c761f8c18c876103f1190e327864291bf1a7c34b83549027197c2a9872d0b9e1a4c46f880d1042204a48bd4ed0446461a48ad2f5283924363c390f6920b1e0c2fc94d292031e3c31e487b819a21ea478c06b1dbd23a605e931091c3058c39194d691b3058c39194c509320db2469c1c526f2060a45ec42b292d22ee88782bd21c1228e06c802e9137056427b935e912f0704a3948918d6e090cab8835490f707049b740018002003408a487584f2544241bd54707c1208e29d85830b0201bc017481f8e2e1d2200cc78d00320ca435992a08ecb1dcc3b286fe8fa7073472d47ad8b06294a3abd4e11bb1) (ReplayFast.packedGroup 6 0x88487a4e4984f2341a722c32917b938d6af48a0910fe579c05e8e318a2a2f9694f8a67297a03345f24e2f92460312339c673092938b66d683f89c07004c1fc4c419c0630ac5fc832f188138ae39385fc9c4b317461a832f1801386e12882e8971f2e3c0f34959a4de25620b2c01f02c91c962f387249c331bb452243f3ac8e0fca70bc0fd0545303e4d7820125050c866078c2f06422fea705c9e707c51aae0e486aa90ff21fc57c4e03947e35041988cc492bb25740da4e0181b250222c4c88706a90fce97583f31de6162418d4dfd8c5a036c13a4df99bf23c4411182171fed28ae51591f08d9b0f8c2c286cc82cb00740b28946862f26bc18b4dfb825e4d6a6fcd0031e2a086c7f64df781fa0a9a6f9c635293613ea6f8c27b1a0d37ae8b1910092e725cc8794de181fa0a926eac635260d37466e885029a6b0de41c28d349ba34f1c0c44d9f978e35341ba8d28875f56bc1d794031b3d349e65e837719d925666938d1f06fa35aa0afc15f12b20da254bc351152e33225dfcbbf1a860e145d54dcd988630ac1bb8c1a977f0e041bf8bbe9b6f35c47368d389b67346c1bd8d649b63533cb0a8cda9b57154410a85771c0526f64de8ec50b420bfa1a2ccff1ab635541a28d1a9177475c45d4da9985e4e846244d759562442a690cd212025349e9378bb69a4305c484c49df8e7e1ce44ef4d0facf213f20cec1a5033934160b084f499f330bc7368c4893d71dcc4f54a938a564f3a07ec0fd152533ce30f858e99bf444c1628cd39f96330e84e844b212d32b62f0844098532fdc7368c0094ab411c29e8f7092bb257452a4a0d820203f450682a08b3f16942cf4c1d8bc2111a51dc7950dfd26b63cc8a3a8c5f18bc48d45e18bc226b260bcce11cda332260ac5e10bca269a604c4db092d30161f5838887233384671839119912f3647f89d6875700141d54bb98a5654e25d1d17905fb0bf47f840e39586038a5c8c75b28692b363ca89969597116c966921a95931e543a549df873a277a563c6c928152b1696d811329552b0e29a852d0b7d2b0601d803d1f952afe0ab8a6088935444b3c8448847b14dc11e4abd983a30bc1bb8c4e95770e0c68b4ab9965639b459e41a18342060a55bcb6118c6316c0ef8c24956b14f473a4ab38b422e9a558cab105960acc8384ab1a36a0ae4847494da1c6410c15a9102833b06740c146818a9e1a02252c79b09491ae609486b890270adc40940f3800a03ca1dbc78d076d1ad600286b4852f1c7414b46258c4a25322d5c6710b55252e094894a944f1e64b35471b8cf2289a043c71b010d2abe26d852d088e0094297849a955700141aa46ed83ea1bb2554c58b07c529de1de8a7694df0ef453748358f1252d20b9c37902e5185630a8834954f1e249ef4493a98e124a28fc0050a3d2a9616582cd21092a8e06e81b4853b056c14e491f923e33ec1958d5095370ce49414a9995322a6c1c08383170d113622695a70a352a8651f8b7b06622eda54fc441088614d454ec01d04152a6e667838517652a665eb8d6506fe33b254bcd53070a2eba33dc67b26d64bca54acc4d2bd630ba14ec005053a0dba4abc95703692a4e08081b4852f0a5c1b54a9196aa310c1c18c2a951f1e6c37f4a85976e0cac5c84a83950a2a0a544cc1918120ca46134a87950e2a2466783791a352a2674f837f19792a1e5d98e9f17452a16ab3838306ea30a2541cb652b9e2d4a540c74f14f7207c27d4a7398be2d7c61a8383241929aeabc8a0e853b090c14e836c88d711ac658411982323482532c3751a4d298e2db89f494c302a41224a5da3f60b9a52dd24d2756426252ccb7d198a0e0c66d4a578466559a52ac0ff1261294e3c295890a35272e4e583e2949f1e5c38c89f50e9a0b6cafa936483bf0df40ef4a4d8f2e1d32525d3a313620b2c4c94a498156110a523c421054d29164a3820a948719bc1734a4189ba13e251fc32d0666283a51ec71913e928ee38b83e28d7b1af44c54a39947228ec885821d1f2128ee10f82231e8d28e68f290f304423de251bca371f22085c8b54a37844608647ad4a35893e482a519cf2f20a6084c82043a98f1a0ea2518cb8f03d51af62d886bd0725237e30e861f11be1d92517c1f504121bb615686ec826304c468394aa945b483c7c4821b22c928ae8af821b1ef528a68848f8f0442488a513c36502020a9a512c36f02b6257c1b54a238ac21a8a4abc16112ad2886aa282e6943f3e048ff822121f52876a9788a0943704fc37f4a198522276250bcc3518ba308c5af878d2b71190e38e8642937b26f46a846c78d8e163a50ad15f21ea08548f84a138432087c8654a0d873606d2346cc150d19282e002801b0e9128265b18b4f06522d4a503c21b0fff15dc3ff907a940b14ac29b86a29407138427d4473877611ca500d5ef185527feb0391bc93f723c480349f998be4e8461d48f188964822361c4fb103e140a274c129073a1b2ca5586c307c6040c0d284bf09d2126a346c8f1141e0ccc34649f7982e30ec1948c6493eb1e5c3a449f3935e504a4f8c78b272252ea4f7c887262527b63c486de939b028c233442187360f8c21089cc93d71dac2f589ae8e471c8c97c49e98ce64d8a4f3c91b0d5214ac36649e5928e081a4f1d5250545278626186cc93bf26bc1f149dd80ca083219dc6c106760e4a4edc12700dd)) (q (ReplayFast.packedGroup 6 0x2f6c56cc6172ac52a567aa913904364362539c87108a51fa658a8b8919e232fc0dc87e894af02f407248dd91ba18e2521d5871e1a4bca51bc0bd26b1289e82582cf227128362d0863911aa23b44f64a09980630044fecae317b63b2c5a649f9941a0a8a4ddc3fd08e9255e6fe87b70ea1177e1cf84710bbe1d424a7c94f1c95177e2ef845f12ad265e1cc88bb132e19e63a58a270cf20a824cbd2f5000a13ec39e863502c224e422e84f492b72f2c5e48b9516da2b6440b8b589287561c521849a91bf2d1c05e8bd48da32c8c1ba8adc8c3b0a4450c876b06d50fce0fa82ad030205fc4a383f288b3179498b43f3830205fc49a424384121bb438c81e583ea0ab4104820713ca1bb400e801f12b506be10e8223226500a622c86090052195c22c8ead0102195c1f986ab00524f6c0f284590c3a090c34a82a1035e14e439d8643241a181c16082ab20dd190e0028f5a8c0f2fd45a6837517ed06be0d785390e7627e222cc0051eb61162300cbf517ee301c60083772741116632b827d048607941f984591e7e28dc1288b9d177e02f46fc445994ae1082121c6570052090c30e84590769090e0028f5b0cae0e6c0f280290f36001412186010c0e265c2a486431949090e324839b03ca195c014879b27b60014368897d144a091c121856d132d1b4632b80290f360e6c0f283f30d9e18c437289bb25ee3cfc73384fd2496483488b917524920afc49d85772a5d116637285ac83cb09f422c81e5000a3d6c32b80290d7a2a0c210c5032419079632880050052195c26386bd08b21e6c46f834d1eb60aa49bc89430dca1a7c210850308da06cc22d89fd0492094488b8e6703ca468c368923a928725f47d482e8921b3e8491b83ff24a1116632b8f3f04a6195c0028f5b00520fcc4c58aea889308641118f6087e7194401486570d56131c1f98a73231e116401143f384a2195c014827d23c23cfc00281af1dbe09241f9861d1d5a14e439d91ee87e72a0c31a84fd23dd0e969fc83a5141d00a60028f5b005105767e59011203100a61f986570052057413e860907fa1e5c486800508da18848f7874d28a21d3c941868d120e1a8422443f382ba0ff476c86570052057413e860907fa243423683f3131e250c4e9899302e226c24a1c02902ba0ff423687970c42116c4a184c8931f27fc5044943897612d427d871705ee13d21f9c3f30045247e48f8a948d8b1c5c27d415d80521e5c0028be30d5605743048c0d18824bac94186c92ae253bc7ab444988b6263a0aec65100521e5c23486ab17c624345f284fb0e2e207c0ae868d272a4a0c36289430ee61aa42b482592592507475b84f482bb195c0148797121a2f8c355846917ca09e427d881f0a3e1a84715839d272a4a0c364815d05ba112412c4e2b9c6a37e451b89ff02e23cc410b905497cb1d3438b87151d8505760ae93791ef10976029857704b92f8e53986ab00522434304827923de4a4c8c784691cfe13ec270935517ca2e665428e6d16be02f457a4a8596a602f45744a738cae28aa014c651005127fe5428333064e2e62014cbe313fe29cc13c827d07fa243432b80291d2e27f471580bd2a9e274a715ca8314122d945a98a5107022d32014c0291326401c22d928e93ff2f8c13e890d1de6140c234890725924834541937913fd2f8e5398aeb8a0627e67cd821722e9116623683f388b64a4a014c3fd13f2264c01483f32bd221fcaf393a117c211646164a738a0647ba486c65104a224347158aeb0f2e09f43a6945125061a3417095212779243612880b10cae09f479f937915d6092413c8be3121a19244a98e2b08da29cc2338993150618d4b1e4a7394e64bac94186c91c5929ce53989f7141221fc9069491070603345f04be38cae09f49bc8f3f15d6092413c8e2b08d238d4941876b06de2a0c9064aeb9c5647ba486cc2b1522310c575890d17c538ae71586090a0538ae32b93791c56028c06280451e7e10ac35580b10a0609249aa8a172bce14544548871089d3b3e3cb85029c5738ac0d7895326f254847bc86ab08da1884233850304a23b3c3b5873b25060ba43464ecf8f2e27d41f184bb29dd38ae32b8ecf04aa1aac9bc8e2b1f2211b422d8023231d3e4605191db016209e423492c906de2f965f28a169c5718c412882491cce47cc8cb907921ea4cbc3fb88cd1c56140a7bcc4c30a0613ec3cb881f0e2e37d427a4f718f161b5a158cf7105920ac48334f71a1260abc8db4f5b9dbe234a7acc43b09f53d5e1ae8748814b068c0da80a5005d3d061ab806e9e23505c6184ef398562a44af74449a6fa19d42244edf818603041ab93669db34bac26447e9817a1fa2767c2511e7d3b2625b84e49d8711044834ebd8c3a16b2757c45f036926ee48d963e8c3b001430e861f13753ab64be89f49d4f10ac3a84ea5a4064802392c3630e493a8eaa48110894b1e6c00284a512493a7e2f09306939b02744e64e9d95ea2b3c57d81df15cd2efeac195a315ad29665df8a589d2f2ba4567838315f5008e8f880231ef53a3e053844685e70bcc1784be59cda30e45748be509093a360ef8bf09d0f19d448d82e49d07317c7368c3a9cff4a4c23492c89cfb27d440f96069cf7526c31a960693ff18d44ff836e9ceb0adc16790649ce71dac2c74e61800a10843b5949a9cb7069c0374e59803a476a727d1f11ef6) (q (ReplayFast.packedGroup 6 0x3cfa521c0192c0a0a6a47bcd4904a60ba211ec23d1d3a2adc56c8d2691bb1044233429b84a638a4174829b11ba11c4125827f01b62e6c2b185031c69237671482e905360a2412a8503084a237450f8c2891bb237455081af271123766cf8ae28537182c71482e90bda092c13f829b251611c4521862d01b637f49c388f7084a4de40a09355036e0ba420c8a210856303c51c8a872a164cd445688d70c721684a8788dc981f303c35bc55d19f10a6e13f824b1c520ba42f68005141e0a6c212937908464d5451c8a872bda542a14dc60b0c0630a46008bf70d1a4e8435b89f30536181a607ce252bce1454454887108a22a1465293a1065e181a35bc6030c16303c35b4e8d8c5a11c273fc2c3057e44d271aca5d1bf12e6eaca8b9b144138b60e094609c574a348f142c7858a0afc163909285630ac4a98429d85460a7415046378f1218da592c33306562c6a56fc0fd053d1de63bc9599164a0dd456f4e299a9211d26fcd08d22120b4491240af82aa02ba1cec39d054128962ee839b258e28941cec39d0612176a6e8c8e910a90d161a28d4c9a93106400c44cd80c21332451cd4908e90a5e3db87511145057e14b815f040a0d526d9c9df08cd2bce57a8af325a22b9a65cccb91d26332a6cfcc07169a2fdc3308c0284e709cc1034d498812259a368c6d1166934d600b92a30a6e4d0a2f1c5e308cd257625c84b712b934ce84382d1242534b61cd829e8d77033435d41df96262c6456981df1619245648a82a08b771ce439f85ba97b33d040174ba78eb639aa41aca0f106a2b7613b8adc86f734d45ec837b174d349e5ef823d1d1a2d2a690c0bd169533d600a81f28fbb283c6368b8719d21f745894cb38f161b6a652cb63017a2be25cfc0c1018600ba3e3c7390e7e1a643e34b9d860a549a317c62f0d512b266598cc506ea2df255dc37316a12a8e6648d1906f22eba535c94706162a8a52eca97023207dc52d4a2199ea11c24efc1a7033e060a46eca6b176d0c1e183830915920bdc0da463b8c7623744ef8aba8f971e242d087cb0db1277e1a6837d0c75265e7de8213232111ae11082151ecd08ce10a8f26823311ac5ce82330231228e68382070b0e0194233446b846611ac5ce46c7a94e2882335c0d5114516ae1b98b9e82b74e749aa815b0b55136607e892a847b2d7c57a8c5b17d61f7462e41e589b20d2a00cc0190dee00642b089970d5208f412590350d4e4e7439f86030d8e04fc002825304aa17b433583b104ee0cf40c481e517c6579456e466b8cd615841a589df02520c74506c26f04fd1b1e3a2953487df0fbc363499786860064a9a800504961ce434c873f189e1f1e37686b68e87399475745df8a061754240401988ea177c3a1801904ee1cf6263834a870f021c14f4161a1da431410d8f428033131c1298255027e177c3a1804b026e0d2c1d983b10032092c591840f08e237440b09385090203cc27b8387034e00842c3846682c31cf4238804b026e0d2c1cc80050bda0c7c12184fb0042265c0b08a0f15ba01443e3846507c61abc5068b89017a2c522efc47514ba09dc09f80050496094c12a813d026e012c2078c4f03fe177a5cac2cb059a427a52ec33d04fd1d0e1a18742911f3d7410a8f9c8e8711d400c874304fe092c129840f189e11c427c87510c6a29745cd47438032092c301873d0e860ce409e827f073e2e546278e65111d313e519827e878f0ddc1e34be59a62358c1ba8bd497c7445c90682cb21312b260da83651bc1299612a818883c7078c13f49bda37e468c9218e29247523765328d4289e34b5427846fbac2e354c1b98d2c84eb09d413f436986d219e66d9838106e634ca33bc8dd2b5d0da66938cce83ef18d4ac383688033092c00c8a5b04a619e45ac88bb04aa06240fb813f063e483437d8e6d1a422dea1b4c36b06d219dc9b5474b8b4254a237dc6fb153119e619c867905cd1bee09b860b0c061d2c37d8ac9098a1db43b887170ce51d2e3a5894f05ce0d2a3a5c005067226bc5ac88bb273a0c746008a87263e28a21c8c5a10c71034e2d0930a8033092c1c8831f03ee26f467c833904a60b9c4a78255031204dc09e8be304fe0e7c51981f50f6e09b4028871b0e961d8c25f8b9501a60e1c78680191cda2cac6a78d511a9207042d09280803335346c68d9f1b16342c2d08018906b168441a49bd97c607dc12a831f03120a244de4aebaa562baa4dec9bd24912f8e1a38390972b09fc4ab8470872307dc09f8253063e0e4460b88bb0cca33e459195e4872307dc09f825304aa0c7c37d86fd027a0d040c4839111762e543a5876d0ee22f2e38c8938972b0bfc45d95e52a3a2bac137826d01fa257a519cdfd08e107de1a181f68cf3253c52d41f78bda09dc33c833d03ee1e7456e83b3076204fc002825304aa062452d8a330c161d2c121876b0eda0d7438b92df098612d42e1858e94670a245ca46798f3a09dc1d983b1027e092c1298255067a0e64519867911752d665ac9586972b2ee410495e483ef32a46708c6b17f6338c58881f70f1e43fa5b6c5d308e92c8e211817c87f733a458a8b8919e20fec65f4a33863e062445d894f15d6296c4ad938916da2c8c1c28a3322120b44109916c96db31346249441189d2d6631a92f29647363c5a08c991b2a364c2d085d695d708244f2871b0dd92b766018c0115c6) (ReplayFast.packedGroup 6 0x502134c0051f51038e071855f0ab2195c2ad94c106463f0c1348320858f071404582c68647038c2dc91c886434c1412c805912e209fc3a8847084d3195ca898259050e27bc982805908e2119c3a882691ada09fa0d4c323064106866678cb1047a33347288cca81c706840c4865701c61c4c32b89210352096438981a10b65248600286f516da25fa2d9c657000a25c413f823f04d625bc2d984748e2706240d089df05ea06a432b85bd296e15fc2c0892d04b201644b341a98cae06240d081a927d6038c7fc94c129461e544908981172a1dac38c87131ec258d435c899c8353067432b8b2326cd06860d481a081c7075c07149218b0624840eb89a09ff31d0439d869d110e16f20f1c24703c52e5600285d3130116263a0873b123616224f7c1890e821cec4f74ac3972a2b0a7fac05304263de2411c1a702a6208a535ca6b13c9380e2128910971f15545c7451d87960f342958e02827314742b481389cab00fc48849a98ce626a24fcc6f72069136618984d8860f0c1c4fc496d8a5e14ac72a46418f2e156c39c85ff0c8225b42c44fef808258227f6c14927c13fae6f082a5004a3d5a216c42d27e1266e32f80ef13353fa63c185f9295d3f6e7ed878f20893f6e62d878918b93f36b12820a9f8710442e14fa98ba625fa7ccc5cf0471330662f8c2316be20f641e8cc0927b156c49e4f9598022b8c0388f9917b603347ca4f9984f226ea7cbd29f01c93e560e080e91f234a74456851486130f8c18489389ef300dca86466d8de6108c336494f8cae1dd24a0c941129d0af615e92169ec3005c00f808c8033182400c4f5780ba03727a7c65108e9041e0d3810687df0fbc3314f43861a08227a0c7b7052e3b2425f4f1f837202f40ba4f119e22302a76fcedf184631145f5887918a93b7e7368c1917c230b443c8c329bf32aa411091129a673c7c81883ff20392f2e3ca94c1179625fa561cd33220526d6806922d089648d2392c4b91369152633a872507c514ce83d917881c7170c56185330ab25734071854912592e6e67185f919c92b2649f8b9b19a52b1e3ac86d8862b0c5456394128b0b16141fc45ab959237e41bf85aa9db310640404ec3a71e27b26e5d4450d0a301a2f3c21f043a3e722dfc45d05ed13ae23382f7815613ac17b453b98022fdc30393a08647372c196832319f5138e48384e309f50d9e05482f70bce0d9a299c53b0a6616fa1d1c3a325b53abe20c94309d5b14741054e9d8e821cec17b4e93aaf64b3a73fd67d1f3139ee0558444943f1bcc2e141af835e287a275c4eb088d15e62fc85789ce74bac9ed84c8889311247db821723191476295851c9cb7140ca624e3582c601621b0c0fd06c224aa718c2bd245138ae9418e258ec64c5270bce1724a2154c9274e178a9a153c9294da99b5242726fcd5771755056e0ad934b0d4936a616792529b3f3da41018f969aeb08448bb4ca79562329c6ba4d8d89c229226c0d2231f1e086c8b44d279a4e4ac26a4c9fb127e0b3488949fb93f64842696d24f1a4f4054689c44b24790a0e14180929a0b1cb44cc4c4f925e06140d481531bc20ce41534a738aa2153c2a6913a935729cc45441ad82aa4a544d58c1c820f06b4083866a8e470c242d640a58736058c052872289eb13d472d8d04981f2fdc9d08c009773484c8d882bd210d2e6e15e818e95bb139c2214ad98e9239cc7ab4acb838238c255ed1a7012a405a55bc8b125d221f2554cf9f1f2e112c78c4aa58d0a565a4afcd2d12bd2a8682982bd229d290e15b82cf20a128965878e6d1625286e04e80dc94170eec9164a098a0a14242858d8093cf131c3534205840a124a4e8c5d913a108f611e8cce935b08242c3933d15510d7e0a3835e889b0704226497387c6163c33148c78bbe06223e3cf2f211e088482041d783ae092e3288e2883af19440eb41df918e0ba20ebc4c70f8e092c0ef95352c0a075c62741af835e3edc10f8f4e91ef2af46d447c78f8e158412584c70d521a9c30496050e7e09fc1cf891b04de313a3e3c651098e077a0ebc1d70f8d22469648e7a8c53104c565427380ca09ca1f7c62907dd20de32b8b2289530e644d64121824212a2015c759005520d63c7948086b3075c1ac47e98ec6279a3f2c1b90fc91f761dd88368cdb156c33647338e6622422b5c0050ad51ec63ca8a0a8ec3344caf446bd8f2a286a306c0050d79120e24181408ac7184430987ec89ff0a544d7831b07d61ec2257c55d2c4208648bd441d9aa239b46c643fbac42445411095d2873b103c3a8410185460a840809354858f0224079429b85360a76163829d095e410214ec2c30582413a14dc973154a4404167903e83bf38a40ef8289800a10947ad423d83822c3a0efc8f704a6092c14d823d0ac613fc55a860d2b2a0a241d98a25073a22ec13b85ed0fba0c7c50781df07f620d42424289847a158c27f860d0bba56549698289156a2ee447b8253053609dc3b08a0925160a7420e80ac8ec3107445193d11e7d13fe14d8e292c0908f6521801911ee094c125829b04ee17b43b0823d15ba18d427f8e2b1cfe37e23b0ca43156a2ee400c88f704960a6c13b81c9262a1d8c3b087e903920e64b36836f034e4de470b940b25051fa65218289156a2ee400c88f704a60a6c13b85ed1542283c3ee81df0fd216845b44aa1a5160a94212801f0416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c52249c58b9a140c27d8727099617f421c8631138929162aa85cd148a140c27d8727099622c43f987f710b623342fe863108e2031422a808f087129167ce85cd241e4ccc3f987f70f4a233443e8631030205fc040847508e20ff4207845524661d4402a8e1d07c245dc2b78a44951f426c0408005084a04d409d846d1c5e059c4bd83c501da19aa528c0690419284e24d844b24923abc81844dd8936112c26e911904a24052505c4f72b0d209616780ef0cbe20924f8c2d925e5137624d844b1d5e0f4c7f1449b93e240949368d131dd610643b483cd0f6a11b423a852f002e499c3109363093612dc26e865907c527c6757923c8eef192423a472583021c944bd45b98ee61dda0ecc1d90b7126be2638474832304948c0406580ca06424cec0d52c6526460558adc931b0ef45054981838638b2090c121297120d60e0883489ff076c27f43afa5fe0eba4b8cec913d11fa63cb8e7c8eef1ddc3f444d18e0e13424a2c195263924f60388f5a83c302c40f0492d8382039c3c5942c86434e0c51e8715064124864c98a009117248461d8c0706fe2d923acc6f711751b8e29b89448c8319043c5878d1a7d19066bd87931a81189e6ba911881ff389c26d853d21d2126c77f80fe88a7114c84f45fb881e553a2cfc4c50ba1114e229841b29fa114e22994a51e79114e22988012181114e85f83d3209e114c7ec859f0a9a2672229d0bf04a2114c827459f8896167c85445f3807e58b22ddc03f2c11167e05b90b28b3b08844c0445388a616747ec8b6d213d1676229859d2182427c05b844b21651676400909e870f4bd448a941d070d165e02a8e6929d90fbe1f789ca80d307d41568dad00ca01a44bd44d98c4e1b8a0afd2c702be294226bc333064e3452267c6f3127912fe75291e28943418c6ad447f9b6233149d08cd688fb158432085ba88a72684854444d82ae0e6c488803f279101d603a8bf887b7131c0ab839b08ea11b41ed816b00a110ce9239253093e4272201cc67278510065098a1487b707140ab81830736131c002938501860d5c488936687b30a049bd43078cea0c1a181c1b506de13641f1414faae226ba03cc72d1021002e005804d046e096c105407598022b8c0e08515115221c4455889510ce07145fd8075141e053c23b84c517fa11e423d8bff02b2418c603830300f2505c2018bf300e20d04b0843038bf658bc229414f97f62b8c0e0851511562234250867f00ea283c44a886707fa13145fe831917e604a41a086c126ce01c42038591151e11d203ccbfb00ea283c23b84c517fa11e45ff847d07fa2b8c0e08515115221c44558867132226341ed83d9029e02d403c80bb0a32101c46084ce80f32b8c05a8bfb08ee13145fe847917fe11f460387851322263403c80110fd617cc226842b0f3a5074300414f980e114c22785f90856300ca0e827d0c0101d603a840107fa1b3c7b7407597f62b8c0e08515114e22742cf80750cfe372c3cb814f076a2fd437093af17fd053e03a867f0b222fec1fe84770f6a12fc52d40758d9e2fec57181c10a2a22ac44681c507fa128423b87b5010201d45ff815920c61a9c92684c908da04ac95d845f08c60c0c348407595c6070428a88ab111a2fec25084770f16222c078859f11da219c0e281671322263423c847f17fa01d420183d504fa52ac5fb83b717e501d62ce85970d9e070428a88a7113a22ac47683fd00e201d403c95b502220c7c3ea8cb30fda14643ac8433029e135a25fcbfb07fa1ed457181c10a2a22ac44688a7113a3d0c200859f0cfe372c24f84f717fe11e45fe812b097e04ac0e29095097602043ab846d0e861884231892d12f6334a25fc3d5097e1dac9c144018d9e2fec5718c0103821454453889d1156223443383fd18e210041ea8f430992572ca5586af261227c418f868d12e2372a7a1cbfb08ee12846e584f717fe561c370949517e931c61fe9249079a1ed41e59431002e49cc2978c71093539d63b587630dda3d0a666cae31802300c73c8bda931711e40c993b484d3075c134460d999a1832134c69d04d2262a666c0050d3a298a658c71528992e5600681e89647170c9cc802892cf47145918fff12ce47345b6c4092861259e5918fff255e47744b390f1294a26847bb4b23964652947bb4b239646477c22591d3016e2db48e64b23a38a57f47bb8b23280d2db64b390f1134253fc8ee4b2392ce43c4204841b239a26848ee4a2180c23a524f7cf9517f112762a882211f5e0ffc24e49a18aa22676110951a930301547bc496f808202324b3c25323be09444b3496b87a600a24b3c0931ffd122626d8058882b160420a8488924324841c2838317ed24865a6838116a51e7e3b1879f03c921162ad86f30b1259c2408d4f7069e2044422838a90470f8c29c945d03151dd69ac87e08ee339d48d790848e27288423a46e38e2a50922e9cc191cda308a2d9c8010b6616f62b387688b730facaa545b39d5e277c3a783d304b23a2419194c10902228c3cb827906cd0c8613c8244850f071449340e381c6095432b83212a260a1c00286e30f2a11d423885d30a8a0f8a143c65701c6030c19095130ab6030400282870b8652dc2de93870b124dc42138823030a067c0e38275849209d2191c76312d50c86071874f0cae030c0bf8181000a03041ab877512fe09a43b889110dfa) (ReplayFast.packedGroup 6 0x1f5440688210a4e08e208ad09d048e469c9088027022e05bc08a91c3069e2de40b892b4822b045c0b7909d106e493c01392f3248e03c40ad8433039604543ea92a7027e3e7c0fb94e482b7009c0ad416fa13a484401382b51b52470c0adce1f002e376208bc247004e045c92985652696056c1a086a513f24e720adc6f702b5045e1238635069a42749088837249e009c33f854f059e045c0b791c303962d6492380f10cba045492587db11c64bb434941f785d60c1429941cba13a00e495a416f8b2a00d409f8f9e822f07dc219408fa48e10cc1df80f124c501e61dd83bd233a48c49168489245d009e41b8251004e11cc32f84150862266c01a80ef03a6092c16f82a907a6385c03c901702e2493c0b78523022e469c3ea87a5011e48d41dd80550aea43bc93187ed08aa10dc964923e82df092c03c8431004e266c20a83d305be405c0778433039648d425a816e8397405c92584330396493c01a80ef03a60eec2cb84a702dd072e55e8097091248fa0b7c4332496072c91a924f02e200d4154816f0bbe04444fa87d508e21e949ff41cb896a103c4e2408f886210540b88473133600d401380ef03a6092c1548523117e045c8d382eb0fb20f743db923f22f20ef404b80530f5501e620a84730e5a092c16f83d31c2e009c21882a900f240540b882d91022112c9d49249234a122491e4079882a11cc396824b05be0f4c70b8027133610c4154824700f23fec0478813069e403c0ae82bd0936404a047c8251ff501e6396803501de05c488288112342468c0e5865f03a6136c3a68079011e129c6048495004a14f4223408f8aea0eec2cb94ed011e21743f784468e9b12d4420447388e6092c16f83d324a511ce1288473048e0f4c20a84311336009c16f90190bf600d407781d3235248dc1a785cf012a4d3c1dd805528c911ce128824b05be0f4c49f441587a6105416f9212882b0f4c478920f0abe105421880271336284c1e9824b0e9a28d490388f1241e157c32f803501de1bf412391990b9e0254239891d22c923c621880271336284c1e9824b146a197c07781d311e21d3401a8a450bf6481a522c3bb00aa15d4123957f233128d61e9824b2421284e1e98251200d266e125813f13360f4c7cf499b87a604fc7c48027027e092c21882a91336284c396825107a63c640b888111ed23e6c2448aa8942704fc16f8a12933704fc16f899b14270f4c7d0499b85be04fc509802708620aa42a9872d05b2266a509c3d32ba5266e09f8027102609441238f1285b300e40b8899a804f0b64125802707a6470a013c3d305b20944013484198120094b3042bd90820af24e2c347099125060788e92917f197c9e94893807200d478c47f982ba05c43f8ca3524251df63f8827e838f071c0c1474d8aa64842392c07b2ba501e691a919d00f24032314c1bb2aa5139e0a984e71d324a52291c171007203bc32f834f0a46045a218c3d3049610c484e45db96a22acc5d24521a5b218a224dc4db1f9d10c6218825107a63f2a218c3d3106e426c16c9069093610c416f845307c2154c2fd9095077615d4290824720bd14860e985cf26c253da24dc2df08a60b64128865f01263f12218c2510bda0f4c66943e187a6421a185c30b13c90f7e4c9890d059e26c2132c61704c90ee63c48892846f1d4c563421d86aa0d742ed874c813716f404d800f077208740078237016e496c1079254877302dc9304237a20a003c05b9214843b02dc852420f955e4adc00a801714a9026e00784190f6a0f2c8158aaf2061003e24d844b001a405426e8fd508321da4a529673079a1ed4236852b0a5e3c8481b8013002e40ac22a93631162129c25a87f3203e1d443d2805507ca15ec1058ff6801b08dc01884dd0aaa126c757909b0e4a07ac3fb88cd0ff222fc3f988210f4a0034928803f1f3a004c2e6920f225221f4922863108ea11c41fe840f08aa48cc3a880551c3a0f7c1f09177094e15bc24c820f23820bac3be400d8a42126c26e8eaf046e426c01f8f9d0b9a003410e91f1241e0b6c12491c12b7a4692006ceaf0936003492284dd142608dc84d80310e4a15540f585cd0a421fdc46687f310b600540078503138a13ec39386a10d32026c1dc941d171e46940d381d90c621c4a007c1671751003624d84dd1d5e08dc84d803f1f3a005c01887250aaa07ac2e680130a4200343f987a5039a0ef46fa84a7096a48cc02a851908620f7c1f283fd0ade15ec23691770ea2082a006c7f310b6003c00680f101de49148e08e8105b6132c8f8843921f21154796452189361374757909b0b9a25048e08249234a026c290920e928308dc01884dd0aaa126c757801721361c940f587f3101a37641a682030492469211bceaf09ba08dc84d87258596483a11bc49b09ba3abc52292510102284c2aa85cd046e001412491a50136483c392816702fe060484d8767007a14840f591c10fe61fec338880d0fb63e64088834d01da0a9c017809d12a11c96040959b013e027426a4237846e13742aa849b1d5e3e7401b81eb0fee23343f9885b1426031404789c4846f13742aa849b1d5e3e7401b81eb0ff61f6c3f9880d148a49440408a130b9a059c84d8005241e09248d2809b046e14847cc825b23820d34338811101da03c46ec924505b612643928941097219ac1f94a4589363abc50984dd2136)) (q (ReplayFast.packedGroup 6 0x15f42c4464f84ee429a26ec64f1552088c26e924e937305ac4a9458f84a219242c746fb8df6332465b837719c926b61248abf030508be36a952f045d26ae7dc9135134249724d3c03d1c11266e0df96128d7b00fc0bf86908713001423180630935068e0d183f485bf2b5c16f8b0e830f266c0c38349190e0c7c7368c92830f269c646899b160203ac5f3807b192607044d58c871cda4ed49d08327065a22b463b8c6b253a04a49ed86c1143203940748c812bf202c406383771eb6062426a8c99281a1af41c4818693571e744cd49a7898e266e4cd8c8704fa269a4cdcc931cda0c7c4d3899b0d56321a4d3c9a704fd266e4cd8c968e671d5430e87331431269e6498c97192a2f9c2d08b010382269c4d58c6b06624a042618c90935732548368c99192e2f9c2d08b01135317e45b449a7991a325c5808c930f1652ec455886717ce01eca08499b86662f9a410c3e30e2e20823ecc7c70fb111f6002847c8b1f1d5c170421da8a2163c10e435b828e0d6a4c1d049006e39ba313cc391cda317217ec2bd05f910062008a1485fb04fc313804104a23f4c17e91ef252610944b784612c5a04ec026805d1cca097c29685e903e60aa48f09195200247a483c91ed02e2074404a83bb0072266a239c46d04be11ca17ec6271fa60944020842512de1184b1681350276013402e898303e60aa412389a7043245e48b78ff120aa45948a182fd077600e40b881d1012a45d412f899b22e5269e9249177249e48cc80a909b241e46940e7800f077600e40b8809504be49144cdc0f11d45260e296898304324924693874308d9260e8bc82fd1cca45d2313c13f13065294200c4010c4d260e09f94a5142925ee13e847482df027404fc09f09a9011e023816e8267011c099430b808e0c2a10ec04704390456023811481ff011c07f46d3808e1b4a4bac0471bed0c0e023830287df011c1f7447d808e11f24b9c047135104e602381389047011c4114287808e0a1a2c4c0470b1125c60238e5492db011c5354845808e21124aec0471fd519b6023866c928f011c5e54309808e0c222c2c0470b090c1e02383069273011c7a0462f808e18ba49ac0471c150d8602383608a93011c2a44931808e2b7a0d6c047035924ae0238972924f011c4d64925808e2572491c0471c5d246e02389708e87011c3a144a5808e1292339c0470ce524460238e9e91e3011c4bd48e3808e3a1a45fc0471c311b3602386cc910f011c4f44843808e37820b2c04702c921060238c1c81fb011c07e4825808e30522f0c0470bc10eae02383aa9043011c6564813808e2f323f7c0471395135602384d48fb3011c4eb47d7808e269a3eac04713c91f1e023894686b3011c1ac41a3808e068a29cc0470a711f1602389388f57011c49a44e5808e13923b3c0471261014602380508eaf011c495425f808e097a3a6c047124d1ba602389248d4b011c4914693808e246a348c047122119d602388868333011c0cc465f808e19d22f1c0470ecd16ee02387568a1b011c28643e3808e0f8a0dac0470369165602389b88acb011c3cb8717110d155e6c48d931a9e58c45e44533aa9a59c2293c2810cfe0b9a080c1012739148e4868d051325057e12681ed03de009c0ea829102bd08162c582048a330ad415b8452895b011c37444a78d321a841aa449b808e071425644958cfe35b2245c31f005111ce3bb846688c3011c09d8e02886f54442f140f3838a03ca218c66f0a8d1056165803d2ad50f86013896d03e50b9e173802705c90f7601393f4873f421c1cf94ff211d0e7e1f0904107ba3cbc01b85910f8e421c20a8fc91e520e7ca184415882a18c41f0904107ba16443e382bd2122436c23a839f8ff61f041f0904107ba3cbc01b85910f8e421c204839e882b0af48488415211610c42258fc888633abc843441587ba3cbc1f09041210e02dc24e908887bb5294843439fa99a4222155c2bf05560b0481e439b817a26ac28a40b9817202cc9a243999aa617e46a742d9801a44da156cdd504b107de3118e8c810312d42fd816d12fa28ec34840479db202040248399008e3b641e68080808f544c1cd82d90736544c0408043008e00c420a863103ee020415681cf0ca237b47808dc71c423c2453980530aae1fcc3fa87a92b4a0ffc76d80b71dde0ef404b851901de03c474594fb1ded0e6e2f680811db200541cd839f079614b412283dc882b07dc15682150426370a1eec081008e09621ccced92ce602021a9c6b319650b7e1bc8b2085b3194472042bd83ae3d3a11cc6711ec20a9a0fbc39f0732538a0b6d681081e11b4230846302da53bc26485d1030e1bdc4d78029010213520b6c5fb096a103c23684610976061c4c184632d02131423a81c512ea25441cc8e4d03ee00a424080b102da0b7c1a541f78b7612020c3ce9d0ba905be264846d135e188429c415b8e761d0437641178b0637ea08ac561078614e2070c7990762099c12140df96a22d745ad92d116bd02fe0139346811f0454047825128f9023e95a8247234e484418f8027106e04540b7811723864bcc0ad823906a6494c923865d213a03c4219816703a2493c04a803901be023c3ea87d7254e22043e2848b017e032c09f8f9f00e603840fb818717e508e62198cb68397210c3eb411782de484412391a7069e04540b3909d01de4ad404a80390222) (q (ReplayFast.packedGroup 6 0x28443287fd04a238cc7d78ec102271bcc4a740038076142c28385cd2cba10e473b8003049a3a6c6ff8e330596044c0f5418b8956016a0a5c095007600fc212816f018a001428385090a0a35dc2368d790972124475d866b11e1027601d80591cae062c02c803b1d36052c7428671049e03c42858509051638cc089803d03d6269c3f981670f4a216c440809d091e566c2928db500aa0f92089c5550aa23b1c76081d702250a2e02c86710a1214142b482dd0d521314673424f80b20b2c1608e330a8e3a420a5c03b03163a6c07882b50cd2052c444882b0ffa0a341a78e77049e3b1c1268e33007a07462aa81ea831700ec02c8e571bfd044e02c86f30c9611f4267405b896e0f8a023c65907c500ee01d818b00b20ff4b39403b9d76016401d8ec70ac21d1402d8ab5100a56542ee804680b700ec3288ec6808f1d1429c8a228077062c1fe811303a227a41458e33007615541dd8db525b2011c22e9508808f0ff496c91db0a423aac02c841b1d82016c32c8e5d07c6011c36585108837156c329850d07a319d42e0428b8226062c0e889e907fa01641dd8db51daa59447488e5d0cae3b0410c96511cba016476a8e910082536c6dc8f612c120aa47428f731d560a2c75a43bb80b200141fe83bb1d8219143298693108a14d420f43bb87fe17ec75541d19376062e0898059012a37fc1dd841b07a2121c1f380051d56109426084231b6a074476088650f861ff43978faf1d2238cc2b4802708620674a2e818b2b39121e0898095077637fc282850b1676141c6c18a8b151a00e428480b503ae3b1c4f48ebb09b63ad40788423084a103c7608db50b2e3aaa1e8cdff0a16141424383d11781121e002846900b2141c28283d117a22f4c0eb8ec713d217e475d845d0876137c5eb874107c61fbc74d85692ae238cc1658b868837044c284850508362f3c05e8b4288370eec04a841b0a0e14242828d97141213dc2348d9d03ae598c6cc441b812a3aea1ddc3bb0a0a02546ff811317760f460b88e9a8777141c2828d7902b212020e8c3d101423712089c1131ba5052e33480fb091d044e02c8ddf2ce6537ca7f83d307fa10246d292851bd2375c6f182211389028e0b68058812b16f402cc50b0a0e106c02c80950146374c1e994ff294a375c6f48da52cb21fcc3d2888121de378c20483cd0796004c29583f9091a12d46f340a39d5e0252050c50b0a12052a04ac0951d75027605180a11395025620d82bd1d8e025404e8e9b0e5a059c6ff824904a238cc01e8e070e4a03fc75a409d812a37fc20d8507013a011471981130fe6216c440848d1d6a03fc758965d049239da089c8b10835027604a8dff08360af476385530a061c9c062809d014602847588e77110a5974437885b0ffa232c45885fd1c6618c4ac88712812b377c02cc11300b2196c04a841b03a2384c20d83bb0cb6016404a80490226074423b89d705a221aa0e8c04908ee142c10789d71c1a53f41e5945f079a22c4776852f1b76005c3f993630f4a43bc25a81d08227016432d8113012a106c2448ee7090e22243fe80491c1a22c471c448980b2196c0898095083602dc244850929fa517c3da8ef513ca36f2244c04910ca21843fe87af090e275c4588e1080b3196c089841b0776154c04a85070a1214147588a131d6a0efc32e84871112220c3d7881510ba11b422d8eab142a39742448059155a365c73b94ab0b9e4184294825b2a6d122620d83bb1426044c282848920c62f1c05e8b3c891314142444a139d76196c75881130a0e141426d8d868cb7112c1dd44899b1e1cb474d411388360eec32d8a1302263ad424f8dfe8227141c28289e909b6044c24484f909f6024ca4a8e771a5e0d3c74d4a158a1614249b64a138cb63aea4f4c44b1d61245e264805112f921ae2858e3f122e4f5232dc0950092106c1dd850b10d6196c71f8e131162245e22587f31dd21e9405b94ff294a3b5c77d90ef1b81196e23b80490ed253fc10783cd294a14bc00b9363096a27a448b865a93d3112c4eb49178a1622c422587f31dda3b44a158dba90d702541dd841b0092142448b849f1c7653fc45883cd294a3bd422587f310d63b9c3d280b713cb53b476949178f6a384232dc44b1c190eee04a82bd1d8e0af40248e430836142c3b494ff079a52943da852f1c463c0c00b8dc91df24d8cb2c84b50fe650ac76e4095857a025420c8ec6812b106404a41d19da2083c76b409588463b0404a84251b6902560e880951f5e38ca0e8c3fd0fe61e941e8840f1d550256019841b0aa60ff42858509081e3aac1dd83d10aea245c02a88651d22205412380271d3639dca7b81d10b9e0254a7a8e850fba00441a6865b01da0a924ebce391c7e083c71d49cb9cee597475848a59d820ffc6da486b80ae36f2392ce771d623a6c43588a488371c94785841b1e9d239622f84d48837106c2128dce8837106c2078ee28837106c78388e51c8e088401b83fd138b0f4443287c32999106e20d8ecc90d721acb2e47258e4a391c472c3d31d991c967668725006e15544e28def255e3c1c11088e5255e3c1c28587a521de2db477149c5938a53fc78349c58e4a142c7d787f30f4a43bc2258ee3016e3bc2392c7251b9d016e2ba850b0a12085402d81e71c6e0f92392d4a51d99162652c8bbf0e4a2a5a2bed6452a9a0014b38855b28b2) (ReplayFast.packedGroup 6 0x2c94213447f804e4d720b2c165041911f63ea8159124d118611f827e886313149b1442795f22cd41938b1e863b41e418e880121050c7618e907883c701042af8657084e1eb4a6e94a31ec21e740f144038e7e0f8a1fac4c312f10c7618e907f2102083c83e844b1d5e3f1a18ec4190f690276002831d14760274191431d800a193453142998e761d041f1409d8b6217fc3028537013a2b32102c577045d06ce3c680cf133504b624b87b30ce6007c09695d7063906a60eb8258825f540448040ff84a25742036d3a3134e26c202fcf97090900ee263846d098e50c402f86eb0c9200ec3cd806d122206a2036c65100da094432b856d0076192402f86eb04fa04fc09784c7049209e407f879b000a4bdc4958b9d0c6222ec23f8999121a26c44c993a32c92173c55b41a982d6119a097c4c700da017c18f827d04a2092432486510cae09e407f803b0f360014318872712fe1c5c191813f286224442368e670ada119c56c80d9040e0c1445d84ed133224344d893a32cb65922050c3fb182d01b637b805f9d5e09f4128864901fe00ec3cd812f08d2273405080291d2a3d84acd805d00be13149ed806d110e23c44af86e514b64a2c0b4c1a9182d04be0978168831b1bac3cd882505ee062e22f805081ff3abc1a380ff02d300a426380a081ff03fc097c42508d903fe12882490c92195c1a3803b0ca21e6c23489cd2862028475980290366566c7b08e6127b6163a051c4670ea23802050c6570cb209e405086ff12fa1b0451740a1a862192432c803b0cae09e4051846d014204bc36080fe825f094412486590ca2082410382970a6a007c156858e81ff195c3248659007609e4051846d01421a7c4e6825104fa0014b4380ff08ce069c0cf8971137103fe1f1843123b6081401f80c3031606bc54140a188063ae403282090416119c360812f003e01a46d6930709ca13c2036c6570cb21bfc051864907c600eca188029250600fc1288e9508c2017438d82e11d7213ac236406b8f1a266a033c75705cd016614c8b9e807700145b68059002e009400f95210bb202842078e49005203fc01d405996da01ac328879b00ce103c77085f300da094423e81690dee0f8c02c86c308da05fc0c08463122e12f40da405982d20d240358067081e3b843cd847d16da17cc03681690ca21bdc3a783e300b20c7c26283f5110e118c52d8cf9026e12342c495d080b31bdc18f8651000a09442c68df1268616d40c6835d0cc613e445d805882d3103c2f98b6d0b3e00a2036c79b08fa16bc0b486fd094a4f3496b802925b624e2035c5f316da0d1c724802880cf2db4031806d00520d1c3cd865100d6019c0318dad04fa1236478936707b63abc20786f7098a1ddc3a788870913296c37d920c878700141e18a46890f19241f1447d8ed61afc2c2443980ba119a218c3e30cc6210220fc0372b89106e061804a882746a48d0849f20bd10262ec87aa87e311b431284fa87db10a4379841f1ec214cc2bf85810aca3a04ae543eb93fa300a1f2c60706362d4c1bc8c1886370dfc55d430389aa012a150c4bb0d9909c6376820a83b719c40ed86a106060a841528153003e0094295801b038a25440c280650e821cec6ed82710c864bac6df4271861209c413f862101b90c0e0ab8a11049212020edc30313be0674497801b0ce20f943cb83030312076c1e1873b07c640d4189831b054e190c2128e728637005c00f80f286270c442c5820d003e1d5a181c31b0ce2076c1f283c30f2e006c39d8181277e40d435483e306060c4c149831111e21a94014805d007e00ba181c18102fe1e5c3ec80290d7a09241818279018211a47ab43e5803640d4a9e8642879f4a7c9a4431b803619c418d86a885e72c4c1798c6c863719c416d831a83b30fc41f6846c8037006c0d1c74514c903ae00283c281af096c07583ea80370f6c3ca86950d361a7400d80d703121cec002848111a60554a6d882303b2096206bc0e3014626ba00dc6f50dce1e549878005079e030c06080a304920d5c420966f09b218ac00d873b01ae068a1e7c6e7000a1a5434d879507ca59bc1e183ce87cb1b9c3ca80050d2a1a6c1f583cf87c61cec0c4431b838a51449b881f128da4dcc3528975007e124c030831a877703c44d34003800653421c4c003116d0a3600187de8517000c3af424f800622e2126c0031169087635981bf2aad07a603088070411068e0f8849a829704a424d411592fa204a051c6f70d3619443cd80050d2a0f0c05193bf04a209f439d87190d3a131c08a80291c92062c9b985ab1496052a0c5ca391241052e0d78606822b001401f962d1d2a018410e40a38d36001434a83c30a71027639c811480b3296c60b403b838a13140d14003800600ec02c809d1cae3aaa04ec09d01463aea04ec03b013a016207fc46300a102860028413007e0d5cacd838908d902762b38409079d025601b821303cd000e04a80a107fa000c02c809d0cda1bcc2ad8ebb00b219bc236873b0e821324002818a800700ec0018255012a3b1a001c0a1029603fc1fe80951d823ac42a68003142a397409f8e912ca207a4719400390ca217c3fe886d000507a610f803b02de001401f8061005e37fc07682c503d2059ca90414b812a229207fc09d012a00ec07f8eba813b025404e8eb48143027404a8eb5012a00ec02c814b1b6a)))) (q (q (ReplayFast.packedGroup 6 0xb260c482a9073e103490982d1093e0b248818bb9241627c48f0440d8e8a006ca2e8e6513f50e362408159038a529c9e48d4d1aca1a2c33c82a91ab6346c1c684c5068a355424b937b08f23764910438d9a9a359434582a90e22358c353882f26a633fc48188fb109620ec48486e125fa355423b82812956484c70a88ba84a712040e282530b66071424082531a9a0aa49e48d650cf21a2ca52900b2ab64de2129d3c904a619e480342539a9a0aa40aa8159294e0e34273867b1d022b2412988ba871b0624154815d0e8a068c00d838d28ba111a1c6d00719a60ad40c742a791321f4425881971051078606381e113bd08264778383274d072eac7858c838f28141064087a71e145a037cf970a2900c63ce897b0b6a01bc1a1808709860cf42b4825102ce0e842d893471c3e00c44f387270f32071c0d689f90223063c66989fb01de0ad408881cb0719021e2da806f12f61e74043833d076609440e384c30359021e2d8806f04fa09440c481c713be056438994c109f101be2da833d068625ec2d8827d0f3a059c002813f098604dc20c84230836399c0438a0f00de069c4ef8471016219ac22f846501b603b414b85af199a279c7b28b9b04121a141534209995e2c64639881719e101be2da813f12f6106420d840f026e0cf41a181c5270a09f4002876f036a126c0a9815900de08242388277052e1034983420983521244133840c810f16d409f897b0832106c2078137067a0d0c0e28005010e16fc24d88bb00de09dc3718208810f09f423885b5027e25ec20c841b026e130c19e83430b6200140d381f113be19ac22f84650b5e279c27c88bb010e24522d7c7990b5e092450889728b7f1dbc49845b5851225ea15bc5b508a60e7c15b90708b6b16d48da82cf12cd16d615a8e308b63075c4bd45af8f324c3a206c53504120cf4712840c8b3f51e4941459783fe4a0a2c7c9ab24f916366688377197d16260e181c11669158629785608a43148450c44b986f212e2189c763062510a63048e288617069418543ed85821dc21b0c1a706c10bde2f082f683b710a41f641a38346076a26cc60309b11616a52920c8b0323c462744eb800a2b620eac073172904e60ea813886e3069c27540a586e202920d6c15903590ebe1d083ae829f00140a7457f8bc216fa18ac12906290d860cd83608af324942ca456597ce30bc624812315dd158629e867113e514ce72985d10051147624f89408a0f141c62e450b8bf22e449fe45078aca1474283827704f2142a28ec50716c614cc7ed851d15f2158461c856519b2066c0d2938d1cda22b418f929d2a7e295a2b2c5610a6609fa2b0caf90a6631842838b6304ee3b2c5f745538a4253aa2a3d3d9297914762838b63184e14cc6308af9269222cc42b851d18720dd49fb451d8a0e2d8c0de8c4d184e14cc6308af9269222a498d880f0a3914ce13e8c39276a22b494e827d18722be4283827917de329485745218d921cca28ed06d141d141e28e8c650a423184283827715f22fbc292c1c10af1141e28e8c651872141c50783812741141e290827f1872318428e8c650bf24e8430a8f6d188e055c11d8f0d0a0e255cb1e84808a432be40e0851d18ca4c0c456929d04fa30e429089c104f22fbc49e87b88a3b2be42928bef019a14744568533253a316453380b105e914769a493b50a3a3182299caf90a4a2fbc06681c1138626fc456929d01d201c42998c3904fa31843e786ad184d14ce4e08e6d063e3d6a292caf90382270413b8279291a30e43138fdb184e4ed418f88a7115a227494e8f5b113601c462c8efd01d2311c063862d292e10ac3894521863e09f47368c388a3b09f461c450b98ca2d8c6308c390cc22be2284c67f1c35141e0ab82911215141624f84b081a71e2406944f1a92a076c51e416f82de566a272c7cf2691133e12c81a9274909061208f4900663f7a01cd287294a2b047ef803920851306311861f0c422a74a8444bd8c4618849f644bb8eba18da25cc14728e912b696485e90e850fb61f68a1e894b0e7c8d582c5055e438221cc0630871056e0ad8a04851b0a3440d826288071ce4201449184ee09140d4448f8c724c9c52b4295852a0b9a161c98107ae2eca160c2c30582114a178c78d0dbe23d442b82f0891b00c44919286801b003485e4415807a4aa21e8c4ad07a1102e01e8ea901050fe6007927a8207040ca4343f787661e821e2d5571ac10a9e22989a7152902de92b927707fe3eca04bc40b286253fc20583c5054e0124b408415079a5294009801700620f2c3da83f7280e14ac2a5852f205a49e489890b724ee3ecc1fc82d12cb2088425d87f3254e123431080b724d2487c1de809702e22e543e9865901de25dc8ec82a50eae0bac7b1907b231512362058474886b0b2c1668452882b102ca0383c5054e102c3da9274878b102c25a851c854f102ca2f840b079614ac1e6801307f212d43da94312d020a9c81780b7089649aa153c40b28621ed41e5852b079a004c1fc84b5054e402405b844b24310a9e20594310f6a0f2c29583cd00260fe425a82a71fa2112c05b90aa854f5a04205804928621ed41e5852b079a004c1fc84b5091a4a1c97087f7119a005c297854b016e0a9c2e6843510f90a9e396902302e210541a683c501de473c15282a706720ba2246cfe1016e112c893442790fe) (ReplayFast.packedGroup 6 0xc46a781bf07da364c3c38d8b0a3622cc42b840925fd0fb620683251b1610a46c88e6d063e0cbc1f68ce2881b07146c5840d1b2600c46a793a1083634ac508824927911036214840d098e3642206cb3f1b1607043c2851b1166215c20644298062353a20dc3751792102420bce6d1b151036333808887db41b46a7840d07da3644aa18d8a881b10245e4831f01120ccc1938d911a1a4cfc9bd8d2b050220f41f68d92881300c46a783a104fe001418f808906660c9c6c88d0d1eb6131c9ed82bd2ca2288412b44078ea61d6c31e43e1860a2baa1d1c54529810cd69a488ad253a070498682231cbd0c9623a809d803619443a7846d0036194401d809d063e09f42d993830e2a04fc0e2819d068e1d0c18ccaa919a624fc4fd82cf09da289403d8c2885db2044049409d80360272157c23b1bf90a7e7368b5e83fb069ca1e41e198022b8c1c68bda830b0b6caad404788ea1ddc0234183855e0bb40fe8839066905ee1d8830682570a7c3e24089989604ac5b08c5b02f6315c57b81c1038a060c61b818518c61c1c0f085070a2e1a3c44b8685115630941c088ed2792300c1db8089182507860958b6107b630940bd8c5715ee316c0e08c4b1ca213146294185830630dc0bd8c5715ee04ac5b08c5b0382312c13f80e3291a30940c285070f2a006c7368e51063e592c629418582562d840c1827f291a30946258c5b02f6315c36792d121aa314c18f95c70746190c20b8474830704ac0188b6082f704ac5b0817b006230da0bdcaf702562d8462d81c1038a05ec6318159260622b494e818301621e1400290af17da3c349c280c3184a0d5c1bb81b510b2078418f807126cd05ee0ac84f7030904ae6258af7037205ec283812b184a316c28b88a926360bbca1d8319180504ae0bd850718960f846018689021e04ac6298af70372059c62d8fdb0a2e4dfc3bd88ab186e0c944468c130946578c23b84791cb6315a1f0c12b18a6312c0b383e118c6316ca278c570a0623621f0d06d02f61484ae390d48633318c83693b1186d05ee3ce8c5b186e05ec1f08c03068e2bdc0dc8c4b0256314c62d8515115622540b3933f182614fc18c8c5708ee396c1f6c26908e90f8662d879d07d904ae57b81b91896316c0958c6307c2300c26285071fb6145c344937f115630dc47687990392578c98a8c13063e4a5a1f6cc3706fe4e821f0c12b18c641b461b8c5b15ee06e49da88b310ae13141f095c7075d0f860958c6318b641b461b852102f74ec4612412b98b605ec60194851166215c095831f068623bc61b412b98b62bdc0bd81b9290a50ec61288ad253a300c0958c4b27ba304c262850725ba571c13b8bed019a03a403890ba82f7316c0bd84c50a0d05ee625810f070a2bdc0dc851711524c6c05e817a87a308ec30e43c7a742330214fc29f097a24c21c6c0cd1259021e04386dc862b0c54a6a4389a94a494a02dca4100b50d662c1827f04ce133a1a2c4c309310c062b087be8593009c1f080131a690b1e38483c6858301c402f4121a85a295a07dd46b063203ec09042b1a8d652cc28b415f870a057a12ac22304360c02129c3ed056108ae4cb8a9481bb11a406e41db821e0c720d8c1d70e9d063e47e946704c5057e3c28945292104462dd87190b5a187c3d840ff93ee2d3c1c18c0a81cb1cec27e40999512174a044c33902be5a1a00ccc350132358c00c81c5000a030c0608357022209e464486490cae196407284691a8a022426181411aaa3534358818f003e221c07f815702b2346c43c8d5a81ff0c7c30d839704a2092412a87c701fe3d940d88d65284252b439488ed071106c69aa84a110f2346a0c7c00508110226002835701123d5c24d40e5803202646b180b1166234fc2d2807b01ca1f34433840682870ce424941118032001406080c306ae071413f8249137634fc23880db1bfa24bc24d81b503fe056426183448133131c23a803b003300646678c35090205646ad8143166207146a6818f1aca06c433f8099063e009c19c834705b633fc6b18a052aa20444359942127de34fc03d85a5295a23cc47588f510962344405863f2c7617b412c89ad04ce08ac225813f2bb902660ce9367058e094c6b18481033a00646679367057a06c40ed94df02b230d469f84c90b4a47c43b08e7301320e8cb2f825884a712040ce8019199e4d9c15e81b1031e05640e293c9000a1314372869f0d2e1bbc1a2937b180a0b742a48258836335340ce89df0032333c61a848102b207149e482e72b0e094c9b382e9008203cc0448061009239cc25789750e3606c432386550abe0f42129c4810032333c0c78d651a9a30d40e293c9004e0ce41a386c71ac614dc2978685027e358c0ac8b31068a130c69f85c100f616947de418f9a9a00646678c35031216cc0c782e71416038c129813f004e0fea129c0e303120b9c50585b3000a3d6c17484af03da0184079418f831216cc00c8ccf186a2cc434e81a31ac6044469f857d00f616947ce813f05fa5944170411193be0064667848102aa05640e293c909860d1419c894b13b24e5404580890b160d6200cc48103122cc40b382a904a60e3439385b3017600643a281a3003651747328110803312040e293c91a9a0e342d982c901c60aa4a5382c10a3200642ae8429027e063c14f830509de30d200cc2a909ce19ec564801907d9)) (q (ReplayFast.packedGroup 6 0x28c8c740f5a00247848f982ed2329010613e965100824d1c9fa852f01ea39cc7b0868d0546094c50789ef09da16948f840f59ec204d43cd80f50eca155c4af825313de12bc0b44041807201240f782e5008204ec3488fef1ec20944123965104be1c6c9c1828f19e6196432488e307850a3e7b0827d02761d8c3b98757279218d43b3828e855740040b891e0851f140452d891f05fa33e212fd6511ce50456ae589cf0991026e32b8039a94a1e6c01d877708da1944038827d04f23d8401c890708be131426a88870afe1dac36086e50a22296c17e856480731ddc2368135098a04ec01c88e508da117c22d825f0e860fc419285d4807300ec36786510c6210e4696929312de00e48898cdf043e026c2b785330ea2502c08a428d8a3622b494e80e9019a39145f0426995d24e8457a4237855a04e6a2e8138840b02f467741bb86160d9c0da410b867258a40df831f2aa6213c468884d26422144476882d05d629fc53e8c3f19ae0e049a9867d058e1c043ad82370e0a1c0c2a68d230b3214a4413810b042a088447e8269191e56345dd410b85ae0b4c085828e820706ec49440f7872e0a32051cc0d063e310409480f709924b6c97586cb27ba028c4a584f32ca228840818333140237340d182e882073104102831f1af64e841bb818905d20a646bf40a381ee3034620831f09924f74102810306ea028c1998a00840b306c1998d2482072d541998bbc81ef30ac606831f020608142e885310052012407b8f3e840b2c9c69f81c10c82146c456929d115221c46068c4118560814310824f1756252c03880e9030703340c1424f838202f407380c708ce085e215844e8207303462086411a7e2c9c0e0831f0a3622b494e82172956040c5d580bd04f2039c0668c8482071d540e2894b020601c49f28950842f392497542059a6e2c9c0e0851b1dfa229c10b93212796060e13c8c84822b15d42bb916e816f526492440258df2009448d409b8aa22872049c4a505560c7416582b521bd01560028055068e024c04d89af049602dc3cd84c7064a29ea05bc9af0076177a04dc6e70de2159c14c86931d72319c1aa4093898e1dda02ac41929fe501c02494310d9e00e4a5292bd2ce61da4009801708ea1ddc04b87b500aa152c29784310c621e6c08a8f3f040a12448978ff5231101561fe9407009250c4367897d0eca00e4a5292bd0ed2004c00b804f08ea025c2a5852f086218c43cd80b711fe045479f824f040a026c24891fd216a462402a857b0306024c174895e840b0c1c8fb911f24b208148be4307922615d47a68f7f045e3ed2127d02b2036244c78e415d8d66093a095c3df04fa04fc18f812b185220dc277412b88ca20dc2af917b04fa04fcae9824b0c62588470b84ef02ba15dc18385a70f36230446492a70ffa41ec7d782eb222a251c128813d11164f2409543df84fa15842328571141e057441b962082bb09f409f86cf060e092c13c8a5b0b2213bc1fd8e751c92158412882470abe572c23486590d86177c3f481670e4e2b240ae824b08660bb4209430784fa0c7c614850704fa0d2c175813d027e574c125831f0c621a24229857d12ce0c148bd855f0596445412883072c42385c3ff83fd07be17ec18c430784a2092c23f86550c8e005c32f8307054a277c51e888a8afb14649094571868209f42b0813f04f20c7c9ad90a707f622ec614456184f219943cd813d07c1157e3f8839e8ab31d8c25b8886876b1cb41da421184223d9a2abcf6108611526abe8cd915211516342949e8a832e9c52945178df64f2454b450d8882110c2968cf48047125c01144fd8daa141a27bc60b2b7d139e2fc8d6a899f086c55444bf80923cfa25ecdf91a5912c62a692c1171d0ede18283b107662baa1d4c3a910a223b41db44a3a7e251ec9a444a1a40a3e1c880849d23f1125e1fe91c889270ffc4c144919d5e3eac7db820f08321ed47d84465977214644b382cf20d1111e20f81ea885357846f542d185a210a422982cd1e4910a616582cf1ea90b461cf873705a23d1a20dc5e90e41105606d88dc8823150452643b58aaa28c21accd9b1cda3562156c7410d4d045e20a9042814735ec6a08d2527622ef2032d4510b75015e02b8f7e803f157c00f82e9003e028c8fd82e6803f20dc29780a30ab2160c032874f0abe045c1528843003e15c477f8258822f157c2ac832301c6045c1338259282636b4b2140a38b061c642ac852d0f620ed42e194c11ada157c20883590abe1564296824908e20ab4051441791e21d3a033c0670695103600285b70a1910267328e8f00a10fb6140937b1a150ac6a1b8bfa84c309843ce8d9104c20fb45e48b3f04ee02f40c380cd125a362a134c1b9146e0e9a130cd4f1b160224130966719c5098620b8d8504d23644044840d065610246c98781167e0fb45e481b91b1609843bd8d7305623b14a1d867f03ae0a041a18d2b1a1e12fa20bc40d04d236440448b3f1b1609842618d72881b343420681f91a5610246c983ed17922cfca1d8d8a881b34341348d910812364c3c083ed1792353c20695b90aae2384695440d87da2f2405e8b3e881309a48368d4f1b220224199841684d3362c1f68bc9081235cc3ce8d4f274239b41c1831f04d2364a204c3ed1792362c59f8089037201ec52b929d115a146c98187931b2641b46a743ed967e) (q (ReplayFast.packedGroup 6 0x50c40238271005208e4048406784fa00ec033827900da02c404780dd01c60b0c0778331186a01bc57440ef9ac601bc59a40e3865a0cbc28340dd941e037419981e0811f09f401d806704f201b4058808f141e0374736878d05e503761618ccf00de2c3a047c27d00761ddc033827900da02c404782c301ba038c5748b2f16622cd42d28e3d26120b7c35785ac81c702c40368067007609f413c808f01ba0b0c128877700de322461a8d5b1ac6033403d81490b4a1f947c18f51150e02443918ab080df01bc283838d17c101be03d806e81bb2edc5a98bb315ae01ec02f408f9cda023c5af8b6f15b62f5403d86ba811f39b41eb837f074e21543f3931102f205245a2406780da36b474a86510f2e09e403687270c62016401d82072a421ddc128824904fa30348c78f6505f2023c2e780910552293c0338e571cce17f446787fd0183111c7b5406d801205fc0c0806d0d7a01042f1813304f20374369406d801206040bf879704f201b439d88bf0346030c0608643000a09f4071835711e20c7c32882510b66399c124930f09e2059c39386310c920a6407781071dbe57447b282f90b9e17f446787fd109203d47b582cb056641a207ac44707160d3c0b040ef896e583a036c00901860304321800501c60d5c478865104a216cc733827902ce1e5ca6080ef08da0364335846301da01947f28207117601b402c40ef8ca20024a60879708d2103c1f980658ada13aa004c0ef0012010407a8eaf23dd002609684251d5e19446d6810b025a103c128827901de293438b8065260e1c9c014820b0ade0ff43288631035e445c1fc800901f904b632895bb1b5a03bc526871700ca4c1c3a794c91d2a11b40148e490223254c233410b81de19443a78a4d000a10442ad85b729923a5459140ef8ca21d3c08586a1277e03bca908a4d0e2e1e5c3f182db055209240329307137a4832085c6512b761d3c07782791b5a548401d8a4d0e321e5c349945101223ab435c40ef8ca256ec3a7865704a200ec526871728a21e5c0b381a304f216cc13e8e67021602440f2935f1c9213a40968be301dd042e328874f0552195cadd82510b66399c0f881a302ce1e5c0e2857901df445c84c83bb134e03bc8ea40fd8ca218c42a885a911921ff49978faf1e750026007854d0b52230446488c50f4a1ff4466932f03ce3ebc2fe8f331e6a10bc004409184fa0d2a047c4bf0051016602c831f012203cc13e8c2b164e34fc5d582c301464dec28a88a7115a131444e929d1a7234ec24c810b0446023c6a1943b27c6345c72d8d3c811f1b0432b833b013a018a02cc0910ca2044413e8b271a7e03f407983410672190466280591a861e5c27885b3261e09e43248d171a7a32140a88711019a3774b29842b0162112c661848113f6023c75b82cb12990166088827d012203cc19c8cc5068235040e28129164e34fc00287270d0e34e435389c90a32533c2368967279224bc06c8058822309f40488d3f05863e440488bab1a7e2c9c05e818314cd042e52b8b26813b194408885aa8123076c1a0809d0672335c6b8809d01222ce46bd81db063e2eec31488550fa20a34428882d06fe30fc344810f05ae0884aac409183b60c7c04e865106820ce46bd8cd7167206fcaa98855109a212c41d846d0c42042c6be879709e2348c1b98d71012235dc36583e30e2e35e497e86e1050211dc13c813082170d046bd8b390e4e042c6b841db81e60e840ed86cf01461e3413d809d2506504c59c81f5050206fcaa9884d264220ec5dd82091ade4f2c12f4209837e188405e899b032a08246be87970b5a0f8c691870106ea0d6a146ca571775076e079827b013a504c1408d7b187e2eec1468cd7065a2eec0ed8d70851b194499f8d23107a18346be427b8d8208e636584c881e704a411c409d9cda03cc1d0831f0146027432b86c107263af42d593a0847301049b340f381e60e840518e6c81e739b401d8239283e0e840798ef3051a0cb49bd8b7d052209ea079c31f01e6234a146c3a11de60c9c5c9425f84f2323a11cc25f18860e8411c831f065a0c9c04d8cdb1a124cfc4a58d7d04f718ec9d0425f8742028c11cce6d1af906b62a8854d2219055e328945d13e903f60e08d3e81eb0c7c9b9407580ea3abc7ee40758162025c20c96731002442423684750eee1ed432c91070d86083c6d94063a41e018c400922680c7106491183cd0ed2013c90e820f001d01060e2804102ae178c2128e952791010635580f5084a11b4310809b1ec20104a5286590cae1ba49ca806312de1004049807480c703cca528621038a010400280630872178c0fe857f035a0bf429685e5096e208c35b40f5884a1334079865114424a4c96c91ef23b6018432c827904e103ce04580f3084a071422640f3838a01040798279062a502c29b82a512ba11a47b040f381e6010413d868d0252167c2128f6081e7071402080f302524e542cf8f6101fa11a49f640f384fa1a32045c42501350106020808b038a5944328827914421134a058259090214d4530408b80820184002827928165354295853513e60a4c0458b9f01e5010621286570072071422682e905c239cc11c4039807259440208db9272a536c13c8251048e09f403886590c920bf428380f5084e1d843c581c1051903d62b4804905520c7415586930ca21a8c39380f482d3) (ReplayFast.packedGroup 6 0xe8434e93a10036131465c93b5114e22749d880050e021c5c7f68cba800b006c34e93a105264ec49da88ad253a0af41508171297a32d4002853885430a4c3c980bd03290a4e56993b116190a3e5c08103196d05fe10f817e851b3484570420583720812135c1ef09ed08be15e841680f30efc03c41f78c5a10520f4c7730625076615e930e83770e247df419d890600a20c8c739196105fe2a7822e82fb06e41cd41578ca20c820aac2bd1501054e15e86c2826713fc099412d8f361e7a06cc221092501ae19c82bd038a04b4173806b09e200243cb851f294e1d5a035c05505ce0d141a38339004e036418f806b02a600640aa841907f505562838c0b15d20b5461d415381b201ac0a9805505ce0d142618347004e0c7c736815507f6141c6288aa518bd055620c805482a70154173828109860d1c19c831f1cda2d0c5a38b49163a3444965946a80d704b409b82e7068e0ce4013831f038a1964324841d1572197ca1086c70b0202c4063806b2ca60062096c05505ce0d1c19c802704fe04b44ef848103520624135836107ee3a24389412d84fe0b9c09b8347057a071409684170b021e840fb865e825b036c23841158b2a4fb444340d988460362079c04d1ef10366023817c81430ce40e2830b0faa11f40d3892e80ab11d4023c0f304fa07140238347064a015401d848113be056409f84c50e9a1bdc18f812b022a36da02dc8bb01421802023c047018611b4079817f038a036435e8051025a03b419c80db0faa3abc0048621004e0aa413e831f02ce118c12486590cae054c16d819100b613220a9c2bd1cce045c31881531eca574417c85cf1ed6269c1da845282a70af40b485231d05011e2408155057a0364013819d13be07149e4846d0c420ce412c8279280a2afc21b80470a7a19641504115863e04ac55c8cf90a2e01ec02740d984fa4fcc06c846d022a03cc23188f0822b04fc06c809708da03cc13e831f057a05b422d831881b309f41a5846d0c4203cc06c848113be07f423385e502ae175206cc12908da03cc47880d9030203cc00484c90d960452079c18926be054c0f480f30cae060413c827b037601846838eaf29d106ee9af81f103d20d040c4846d02a618840c081bb03b2119a0ddd35f03e20624061846d02a6055422d81ba83d3062401d827904fa0d2c9af81530312060423681e903b3076426441e98eee06249af81530302030c0aa81f1038a07f429a81e9037704fc0dd42858cb2121a13dc03b03c104069a5810082bb0e540ae4273879e299a11cc3d7130208e4161425f840209fa104c49905cd065648781952ca501d603a9102840707d46fe41e786520ea206bc0d704fd03ce19c80f283cb08847d7943f0961078e27c930703c613ea0ccd06d0012092413f8a330d421a64004906d04fe035c09b826d00a21c4c0cc88f114050666350869900121a740f2906d04fe035c13684c9027e044c19c87b70e2604f40cc805103ea0b6c0f383fd0496009c72b8e67055219fc058831f28a20bdc3bf820902b2080c1084239837e2b6a101ca2904722f9492482031a2216841eb83c4847326047368513115620c4476823906b252e4681423990d20d4c67e42118a0e285c4c08e6d10d230c2104c7b70496399c9838535041a05940268209222e3de47cd420982ce080e88b92490442080caea89a6822f107c08b42039e6e167485141e78e3209241b541e58012227a0f1c01b28b9078602c8090800b00141d141db800a27420e8c005094d06ee0028bd8830700141804181800a2e7a0a5c005029505e6002849a82a3001427a4133800a0c5a098c005125504b6002866a821700144f54107800a12aa07ec00506b900be002802e81eb59fc31d40ef80c6088c02740dd95060f1a00fc113003d0306502820a813f3cfc089809f1f0e08447aa409fa2c610a201cc1e3027e00e423a404f9f12013c4008f92809f013c7c74067883211d2027cf8900ce3c5c95e8769009e3e34225820f1f15023e15c839e8103173c0e687ed0fd61fcc40a800703a101be05881dd0e6901b61338e7504fe0cdc1d883b304e6161c0dd40679d5e3e22032c6bf0101003614c8821120d002632b86510f2e0024036800d1cae1b0a006c00d00ce11a413c806d1b5a566c50d809e801b19441288e670e4e18c4006824900de3d9417c85cf0bfa233c3fe806505520302032c6310ca20944733800d00de3d94393879700da019c12482f90b9e17f446787fd2ba20024324840f00ca00a414c803b08d20244a2e830f262e04f42468f6b001e07ac10a822105963c9a037c79704f201b46d680090d8a09c2006c6511cce01bc06e8067083e079c3fd87c104f211a401d850700da103c1fe898d01621944047800d001e3eec6d7925e80df00ec283806708d209e4036800901624b246c6935504fa01bc50b40dd8ca2399c058827900ce11a401d850700da103c1fe898d05b2023e318806f188a2d7c57a8beb1366033c30d89d501ce1f343e48831264221dc9e58da72802115c0fa95a50aee10bc01488c10fda0c7c40687a5254e080c97889a5050a51aa037cacb2ada2bb457088a704fa4c8457493cb1cda07d4245406780da36b4036800909f6019c3cb865100761ddc236806d2a4209e400480050e2e207c02382710d4213240b6855907e20fba033c79700763a5413c80670e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2400782210a0e3a5c034872d009a2d4c10e8b4e809b06e4026406980123a0a026c7810e5a0e0c60586b30db623cc4579303186900f60608001008e36b401d8339004e060c7b5803781820004023805b0076009c13e80091506092431a8501222d0006060803b06720d1c013827d001219442348001006e013475785d50a0601440358a052aa2277498b8f651ed608840074037806e3edc060827d007600dc79c80271ea200f43288fbb0aaa0aa40f587fb0fb601a4004850280d3009c7a8803d0552059c035823505b63dd201bc001018200ec19c834704fa002401b82151d5e01342ea850300a201ac50289dd1eb9013600080c10076009c05095e4806f030401d802700d10006060803b0672009c1548001006e0134034ceaf1e91013620783fd0c621544026803d1b5622843fa87a91d7e16a47d28f5f0ade2942026c5510ca218c47998f3b1d7e50fc49d403780023abc7ce4001881e0ff4060803b004e000401b8eaf223100de15480090ca200dc02688f925dd0136852925f0aaa102ca9681d502ce140c92d4001881e030401d83470a0e0ff402d8339055209f418f86510c6201a401b855101b222846d587fb0fea1f6c3e087a9010602142d4804d0ade15cc106917f20ae00040ea81e507ae0e0c2e58c3480d3030401d802700d23abc08b4069881e0ff4060803b0672009c32886310216448c2a6825d219a01a429593bf222101a610680692241042e3288631299a1f0c4648ebf0a964efc733405b80760aa40608027009e018c318805b07fa19440d6839f006a042c12e840f024e028632c80a0824f459c06c90c88143030401d800904f20ce40508dad040d042e060803b004e018c027822100e9016e060804700123abc2104045809e0884031403b8182016c757803b024e09f4004804504f6140c26494e9241a12d452d8a96808b030409e813700b6248c0228eaf0076049c13e8009081e140c2c783a51452092452e405b9d5e030409b812704fa00240238469098605bc02d805111e20564143848880b700240608137008e11a413e84c302de3abc09e86a5024e0c7c0f8810b2a06542422c82510cb20c2402d410b8182011c00481f109f204dc13e803b06963abc09e86a5024e069c20784690ca209443248659049215b4085813104da25b20b7c92f112207c4b3b84f8824f002401d86a6818300ec757865702de09f41288279001200a409380c1053a0ba40da888b181d03060938dad018105be75780291c92094413c800923de01a4a04820b0a56281431884a103be393c1d2413b9e1e112c7a5401980322eca09acf0d04fd01be0378057026a40040b780412a7904d60378057047a47bc15e91f31fae112c8f58135027612b211ec057041f109401c406fa94a015e7bd805710023e1202bcf7b00ae0f4c7a240579ef6015c7578f1480af01bc7bd82491e2a08f42258f7d1f02083c02b423da57a3dea117cf9b044647ba0dac503035d06861109176831f39943a196830369060e13c8206828b0abc13f40eb819a051c0a2818e813b029c369408b813a11540458470813b331c0758b7b030618b40458cd1161e333c9a488ad253a22a443880bd013a093a0c1c08b04fd05c62d08107972e4cd43ae8ec2811703ac5bd8ccf011633543c28171198a041ca42408b999e03ac5bd8183198a022c0b84183999e2c3c00d8a0f090a041e456929d161e041c52b417181d62dec5878469198e02f4067965281d7333c0758cc5047a2c3c26384c3141e332c664878b0d62146c45588a7115a23b444e929d02e20c7c09b94ad2952335433f818301625a2c1174183838a0bd49e4956e82e303ac6628171030310944694171816203ac66284c7141e333c58782c1024f07140a08127024a0602075cb0f01d6041e03d8bf681d703ac4dd8b0f019a09e463440eb999e022c11e8ee5161d027604e8cc507aa333c6688b0f047a03ac66383e71996035ca9440eb8a8e39c206bc6b128b6065c139409d99a22fdc2d18ccf161e33441ea878f047a2fdc03d840481171e2c3c28a0f00363352012c46d0f2e002421280290ca24de4a2e808b120e111422084c10049022e34681830ad2109439d93790d1a1e5c004802902261944324800d06220db404982590a7609e4a8884dc80c337f413f401b898e00143ca832502a900164d786950d3603ac29c80050dee103434e801b04fa131c1e580291d421b9406b94e9013a4832002c6f701161e74212803900361a7408385390e2e1c6434d86e50756100c37b80d702e21e54262806127b61f1404981a1000a2a1c2c2406180720184510825f04ae081a06bc79d0d2a1a6c14780eb01ad0a3e39d853882e30a3c0b84293906a146a083c6950d36041a147c69d051e33843ce869d051e332400d8b810e3232dc1ba90ad16210a3e38c879d0d3a006c14782a115450a3e3ce801b051e20fc1498b2b11d22eba149c79d00360a3c41d884d04724fdc48c83a6851f1c5c38c879d0d3a006c15187170e321c0434e801b051e2a8c68c8d4b05264bf41ec8cfa8547361c6948a8728ee0fb497e42a186e60dfc5d04293897251dc5e2428fa76a22cc42b869d00361e4c9d08e6d05260a3a002d3a1003639b40028293865a0c6a002c00500361a740e183a12742131465c8b791ca22e1438b81718d2a1a6c29c8107898e041c075846e800b) (ReplayFast.packedGroup 6 0xb9c233825901aa0d8ca0240158086004c0008651002a4a4c3248419012e044423640258026106404b875108d9005600980150072088c01d803700021944012893f0daa00a62638506804b192432c80130086005401c82230076000432889070052164401b846907fa1a4c263815b04fa017427d850300b61c5c01283f5029e17ac13c82470416399c07991128077106401b4039806e004c20c80010ca200ea01bc0130002194401b80390077195c69640398002004c3288037120e010c01480150b22088c236829700b20ffc026816d0ba224fc03284fc806f025c021801308da188408840158086004c00086510c622aa4a7f8fab006e012400a9673250e00e40bf8f230376112c7d640398026194400080431552025ca7f8fab0aea3e8c78d844b1f4d00de00986510002010c20c8aa8802b0004328813b1ea5004e32b8015002611a401b800111a600e4767803a8073005401c801308d2012401b86512ce60ba43a781af00d209f4445403b802600e4234967302a500e6009801508d200dc014807d0cb200ec13c806f29d200e42818ac500361322037c01308d200dc00a800111a500ee13e80130cb211a402c8015006e00a4037803b23dd01be0098469002a00dc00080a311a6006c779850300dd01f622d801280d3004c234845b04fa280401b80011a6600fe5428269274202f45af401580260054310818c802b0054009401d8b4a5794507830527ad005622f801500021944028803f04b10056013801503e6004c32b852d08d2012401b845b08be07840288e6529d10056013801308d2012432b80370c42116c0f08015046e53a200ac657002611a401b845b0092009c0f0845f002a53a48ed804700a2138473286590a0214d429e856a8027000496483c10026009c034827900fa111400a801d1f9901f629a852d0a1d01a6009802704f201a405395051bca1112034c01304fa01a4013850d017e4b2403e9509088a14b429e871f03e6005c3eb805102b226442708163054a04b429e852d0ca211b43df874714b6297447b86571b0101f600980ab00a101a61ee852d088a39ec04e40138026110c52480a709aa004c13c8a9f12d5004e1e9827d259218d432b8043002600a413c864308da131c0fa842b00d101be117924880d301a403780ef00fa02f4368833315fa0344594407d80fa03445b5833316e501f65e08bad0b8a2f0a037c28d01a22d5c05e8aec80d301a40378223142e2b2c57080d115d901be0008f1880d3000480a401387a6010c00092c90ca209e431a802923c247bc8ca865921ce136c142827103d2004c00e84450a5a07cc15491f3200246b47f391ec80bb07140ce4043884a00da01ecae91cda2bd2011c0430046017401e86510cae399c32480370002090413e954f13a653a42e493a308da476c029809508be0a143eb87fb0d5e141c3e08047027a01f411c8a8508e626c4aab82f111ce39fa01ec05d0086194432b8e67004600dc00082410c62241c8898d2d08da073479483ff0fe61fd402687a908c605b449f803d04fa09e46a489fb02ae3a0c3968681202e45e491f80530aee0ef453787ed01da171c1228047026e04f4028850100962584052405d80460004328805d120e11b406a8069015e56da034c0a900a1017605580a700a1010e32b8659004600dc3db804329d211b414b805d0bca137c204405d84f228ba021c27d231d008e01b80010ca200a494991ef2a9e19640118059007709e401cca2f1cb2081a01bc071027e01bc13e813f08da026c01d8037008600e402e8083186a09e432c865700d1020e03882790cb2195c0348a8515d2017c28340698c42000432884011a0e0c54a6a940b062214d41b888e52226087c696405d80e200ec09f809b0146017496c8039006e004c02180e300d20ccc3c982390a3622cc42b88ad253a09e40418427159e040c573968715c5020e0918a57169501a6507850700d25a1c13c865729aa1002034c507000201a43cb8497080209e4174819104e101a693793a080bb04fc04d803b007201743b080e300d20ccc6009687229101a6507968717c9017609f809b0ec2038c01d8239007201c402e8a0f17aa2d1c46f96871a62051c9cf405d84720ccc3c6826916be37441d6405b8532140a026c0010ca226d2020c0cb01d100de046846d006e0174020803f09a9010601c803c807f38d443a403d80020f0201bc62108710006000803f006e4b640628001006e00ee0238040806f1094000c657000100263288631140e45fc24e90d680030004a1880c10002011c0048037007604dc09e846d0a0210ec0c7403b806e00f40608001008e016c01d8339004e09f418f8dad0012092413c8207009a18d407a8a8300f61de2026d32308b602dc88e918e807b3e6c06080090002011c28140378ca2030401d80271cce0004023805b055209f4004803d009a2a0c01b834d088e1fcc4068068809b00f4060803b004e19447338001008e36b402d8339068e0aa413e8009009a3d2422387f3101a003c04280830c7502162d2895901070d34034c2491b3d013632881831ec900f6060831f04fa00ec1a3833900b60004023803d009a00240418085044201a474b838302fa30d2042c0c104fa00ec02d8001008e00f4328831f068e0ce402680090a0649ea034c22100d1020e18f8651249e088414f8b52809b)) (q (ReplayFast.packedGroup 6 0x6fc041850b19d9031e0458025003601ee51f8c0080af006c54c83db06d100960418b13180200ec02b802500f6022c0df874b0ced009606380831626300402b824700f6022c03287e110a2214c40488d701f2283c00d802481f3031c0ee808318021684553822504063372063cc01018e01ec02b40c78076103c58980831802022c3f088550fa22134990885311ae04b46368851106220243c880f90eea211ca6180b119ba031c3a88a57170e04ac0fa81270452283a095c10b090239940c440f99626020c600808b0fc221543e8884d2642214c46b812d18da214441881bf021a04c407c85430c1e337406d813503ea04ac062810b03fa120209ac08301162c4c60087e110a220c409382fb141d049e09380568263015c04185a10436283c093c341098a049c655412d8c2e1ee415d821b11f904ae5c3808b010630046fe82af045a32f45438da32ba21644203407b81062c4c13b8349067a04b4636405781062c4c0868057025631b430b807b011606fc3f080f9109a4c8447e821b180101ee0958c6d021a015c0418b13180201ec66b80ad098e04b61718caa825709dc086805701062c4c04587e1180201ec17d952919ad049ea5c8ce6824709dc636410d884a00ea075c79d011502ce212805680a73f0402989c680671f74259402b848e0072001c0851ac61e3c0868d6b02462edca4288a7115220ec46880031a3e25640bb870906b6283c293873080073c3459a80851ac61e3c2c48a6d14d2322c14980851916185c0868d6b166a358c0918bb7290a229c990887b14d229b473c8033016622b446b878f29a6033413185cf01d617d41328053292620ec68f89590056000a091c159090202140868d630b124cd4454887109ce595208cc42b0739045e0b18cd8821b043444d8bb6821b02146b18d51166a3b2c6458f0d1a3e358c59a80bd010a162499a88a9028e1e3c487810d021222b494e8871099629a407382050192032c08b85f114ee113a08bd335115221c4735861114ee114208ac6a7287249fa088c0db00c900de367801b02321e7401b410b847e1c82081c6b5298103f661a8c512b2e2bd2000c001026903d60008a0c81e7000412f40678002019a036c00100d903be00082608113000404440ed8002072a074c00108c1036600083ea81ab00041cc40d18002176a067c0010ef903160008274818300044d740b780023f6a057c0010c5d02ae00088a2815300044ad40a780020eba052c0012a15028e0009402814300044a4409d80022e2204dc00118dd02660008d98812f0004599409580022c52048c001176902360008d00810b00046b34083800233a203ec0011ac101e60008d1c80df00046ae406980023282030c001160d01760008cf080b3000464d404980022dc2023c00118f500fe0008d56805f00046b440058002012402382990e8a11d4238845b00b20174033842500de190c02684fb133a58140008475084a190c33f809f08e2117c22d83fd000a051413a8061048208b403c84c30606276c01780ed007e053c04c806900020224283898f084e1d8405e93b100be09cc4cf8ff301921ef201fc53b07ca0e7c8f0803f058a3f72037c00100b2062c238406997320842030c00100c10196000827e80bb00042388049048e37f40238741000a04e4836827e80b3000402c819b034a12b43a280470e8211c4732804908be106c12c8005027201340138e6304fd01660008e65034a11c422f88f10099012600087410e761bb402480470d260a640028059034611d402e82e1061a278202ec02704a2060202cc0490e821cec37681d1009b00047ac8470809300043a0804903b211c422f8005008e04e4a2e8e650e761bb414c86af0cfe013412495211b5a37cc3748987041a024c4a88a0f2c0a06dc0459557066614ea026c00108ea1d04002804702725174732873b0dda1a4c14c87450352095c8e8831113c50126002945d1cca078c24084fa808f000422e8470808735b43cc833d0f8900f600091c68077000423a403981fa17ac555403786f6283a012c00119da17e46744023800211c200ec56926961a8c00d8569003a0b749ce401da6961aa200ac50715e62bc2009ca9508d608aa006c03d001a31140d98c34801b1e2c7369653019e30b2004c6930272006cb1f4001802a0004013827d00110006000865100260074011840f002a04fc55486571a5a18c4889849d0099002613c80010ca2004c00e8907002a008c207846907fa04fc55486490cb2195c69680390c62024417585df19a61c9c4498025001a04e473a91131cce0794004402580260004328801d002a334c32c802308d2192409e8279098604544fd831f127e04ac1678c168047008c13e80010ca2004c00e8907002a04fc01c80270c9208dc18f83188047004c3288001003a005409f8aa90cae34b418f8631097a444c1208f29093a1fcc13e92a7231e008c02682eb1c9241ec5d1401d812e005409f80bf0072195c18f80130002194432484192ce611b423380d513be009404881e104fa09640ab850307f2007401d402584fa009432c80970026192420c846d08ce067c00a967305ce0f8400089df027e02fc01c8657063e00dc9c185032bca05a401dcb991a6500e626380150dd6004c000865108da1924142804702d6119c028809709c500de324846d002600043288025012e) (q (ReplayFast.packedGroup 6 0x2e017803b000e354459a80031abe4d2445588951a06130c29f8d58800f00bc01d80010b420044595956d115622b447688d701a62bf40058b37000e2cbc097805d163616843c7875d0dbe0cc42618025165a0f44055400b8d0a17e425d8f70800f0044000802f165655b445688d701a62bf445588ed00ba2c6c454931b114e20ec4048933126e168401d83fd057a226c08b823915ae2c841778025067229e49d68407012a1d7430885f71ee219fc34183230ac61faca0992830f76205414081f504020d7c0408007001601fc1134011838200bc00085a100764cd45b48b97115622b42fb85f90be21d743098895253a01cc01f80bb017a02d403c962b00de2ebc4b289690d06130c3f58bb1023a0042037c42500dd01e60e0802f02e2000201fc001005e16840e08107005e00048108071007600fc037c31f0c8500fe2d0962b06620c7c81080770f1e594c0648b970c261d745b4806f032a00fc06a8a7514e21a0c084934480df16845cb86131cbe07041fe8965175e1a0c26187dd01ae2ec201fc67f2ca6065c15e8195018e022c3a784c3068a0f4c27d84cb04a214743fc955c803f007c48e403783820482017c0f1006e024403e8097038200bc032948d113601ba017c085007e1ac401b809101de01f404b81c1007600bc2e581c5063e02842129610806f000401d807d010a028c0788037014203e401b831f007e1ac407780ed004a025c24288a9263622ac44a81c104464e4c342802f0aa601e201bc03f0d6203bc0768025012e1214454931b115623b44188895038221a401b802f01f231fca5c808d0a4201e603c814701063c7c0cb850481f3025c24288ad253a295a078c4c3007503b604b81c106621a2443484c3007d032e707968881574b4459040358bf2123a014c7a700c9000661a800116a602245749349115a235c4538877005230b4251842b006a3fa461d403595d20224998842d186500a601483d500022d4c0448ae92692229c44e803500ca52343a88c190856525c44d8c32805300045a9808915d24d24453889d10ee00ec7388c2d006a0194a468c1900520bd461988bd073900a657481c1007600a404480b101ae048a01ac00116a602245749349115a235c4548871007630ec2fc890517c2231c058811908a100060448ae9269222b494e8001040a30b2000c03501122ba49a488a91d962f840b38a8500020f9454188711156225410b862d01b600ec26c875103ee02ac1ea83e707d209ac78881d1052a2aaa01ac08915d24d2445688d711524c6c01d83fd00521e244cf89a301f218d46198095029250640418f1f006a032c06480ed0f4603c43de40ed806a1c2c38784070b363812000c08915d203b460c800118664d24454931b022a2d4c0a494ca822b02245749349115223440768c19000230cc0328029291a30ec2a28c2e81db0224014878915d203b44398b5281db00ec1448ae90382022499a88a7115223443958c3b073e227445588ed007600a418f8115004a03b44348123898630c208ac31f0052226c19c8c2f1866302c370849f06a503e61168ae9011208ec30c8be081db00a43448c2e805300a401d40eb868e0092037c06f01de00fc728807881b30ecc0bd40419f8201040fd40c784a60272059c2c5073d024e17080930049027617380248137445421a855e81170a6c174802480f723a446d890327f5017ea4288a911a2229c41d870906fa05dc839934d0a4e009202bc205264e2a9a01bc6b12959009601b8b1100be019401b805700f61e7450780252c0a0cf4654881717f50096012803719c901ee02f8037030d009602f8037030e00c404580cd00ae185c01281c10f1e2d3458b807b16fa207446d88fd21420ee431e821b04322ddc507833f0165022e01281c100ae00dc3c782b1290901ee01288af290a00dc5c0405f806e015c01293491166215c13b808b0fc2017c51f8bfa80bf009413b808b215a017c01b807b07b60d4203dc0370df5017e01b8bfb04ee00dc0458c17003628fa01bc09b00ae009404e808b03864cd445988570182283c01b866717b500de01280c1141e00dc04e808b057a39b42e2831f0d1a2b8c3218071041e109402f8e730162095a01bc07b013a022c012805715a642b404d8b6703864cd445988570fc2031c00d8b8d114e227401b8f0d170a13145a68b83066a262c23c8b7f07aa3a9c26840c7947e2d3204ec09b00f600c413b8b668137096c032807b013600c4569409b80ae00943c781c1269250dc0188b4c80f701ec0608a0e80e701cc02040958b26184c61e40878856134a03dc02500f6022c736807b012a1b3c0458a3f063e059c012805700ca1a3429d8ae302523364a0c819b2a7d01ee04a807b012a1e6401281bd02ce015c13b815501b219fc2d08086812b026c04e809501150276736802481370254367808b147e009402b8c070d0a0e0c782409582ce009428181bd00ae4cd445688d704ee025460380d318e502563678057057a17e408a405d8d660cac2d089ec80af009402e8a0f0f16015c04580950062027413b809b019a020e05e965280bb03ac02bc057141e00949da88b310ae199c0444057804a4e841d0801b00ba0e0c07683db0139009602b802519d9015e02b8031170e020c5898b8b0245009602b802500f70c7cb024057804a022c063805700f5031e063808b1626) (ReplayFast.packedGroup 6 0x2c0208277002a009418f83410022463c261805c802b010413b8001021a0774005824b1cce0aa422387f3254e0b6c18f8015005e0d1c035803d07f601660778239014e0bec20e403d820a250c7868e4a805f002c1828048802b010413b8001068e004419c80150a0e0b6c086806b063e096c8c7834500b2296c2af806d04da01cc02883651be50056044831f15de08c4624400b807a002c00a80610cfe010413b8001021a077415e93790c86399c008802f098e141c02d807329163c3466c80e523de0ca407f4073800257ccae0914880b7043402781e7118642b4608402f80021524af7401580c2010408681dd002a053413783110c86016c0d7401585220184338804104ee0004140810d01120af49bc864327160044ae483450986131c28380690d6a09ac03991ef241a514437c802f1536005406f93490402099c1ba88a70072307c610889d010d01ce35a8299000a13640a7406981ba0002030c1dd05d101668bd96211f82574a024c04904260682024c10d111d010603080250092044c0204049809201941db8061004a092c0ee8e6700220164165806880e301dc110823280d3043482a8ff51e6101660868059009d0186024834300c901667fa91648093012408681dd0116019433f937903921f5404f802c807b009401e831d05964782024c10d015a0192005c10d03ba002a023c31f231d01060ee8ac2807b0afc059403784ee000a01ac065005b00c40018089005a00d401b8acf0a4a2d9201bc02d006a000c0de80890c2e00dc9528afa806f3b2c044403580062bd40448c5f00622e2c5af402d80620af40018799003658148368507063e0cf4012802d18222bd45af81b9006a315438b881f1006312400283872cf202f40b98c22806b006c28380b71892052457a81b9019a304435989b7136600940448617057a0e5c344810f19d6308c6b68101045a4ce407b8819103a206c08d811f11da1f9c14586d902ea1c2c387859b0b2602e2016d605067a0c7c00d80b70a0e1e6400180890c2e00c415e8397005a2b3c57281bd0d6600d445588a711da093438087490cfe4aaa01ad335011100b6b02833d063e006c28380890062000c0668035005a3b2c4aa40358112073c0e9899504ca20ccad6402da0da581419e8799000600c401280890c2e3b2c0aa8e792ac613945a88b4f29f20a0a001c02d00ca000c01a8037057a00f40348b090bf226a40e085410cfe00c45b9815f283202f401282230686386c802403780ca1e740018c9c806b000c01b8035007a327201bc0031612006c58540358006019401a906d2c0a00941a4803700622dca01bc00300d21e3c05e8195021e061a01ac00300ca1e74651400f8dee114a001c0370006168400789a9006a1e240388065006201045ba8c3d0eba02b463e832b019501060328003006e168400781c100f5003e008806515fe00c403f4003960a01940208065006a01c401b8047015a02f40b385a1057a31e43598049004a000c02c8379190631d46b6867f0226001400787ca80b31e6415e806302262a02001c167193e01cc001404980ca00d403880ad18f21acc15e803720da0d0c64f85f90f961424802404782ce00dc0328331065600948368c9f18f2000c0fc8078806f016403080650062012401a80710f160704041851b032e22ac41880ad008e1acc1958255019500d6032803500c201643c580370062012201ac5a10f1200ec15e8065006201f45828b6f006a295c64f87cd0f921f44836960511da20ec46d8025063e0cf431e840718f21d7425c86d9092a320a03ec065006201f403fcad1037a4cd445688d70c7217e45859605063e4a042618b0280fb019401881c1283226a45ba807bac0a0c7c083407999060df45b74077a096416c1098f3880e7327c1c28b6e80bf5814056820f00be502c3ce8a930115017e0e48e2a808300c45b7402d97d601940c3803116962b840e080890f1e26144c4851b115a22bc94e81c900e60aa43ce906d0a0e2fc404a805f0d0a15045ef962b0bea17bc31981f917ba057439487070e0600b45f487ed256618d40b187f30082091c3ea838f219101ce57080890f1e00c45a58025021e0a340ca406f81de363c2eb8b4080bb141c00080e31cda33e434480fc80af09bc49a403f848e099c79f40338eaa07b40f78143155610fc01c402f80020cbc012831f10c653ac8a4401f886a289a00cc95907a2006473689ff064e0e0c68a401997aa0e0c6d0401187fa00ea005c5e71c9d001e6fe802280071e0c2fc807a800303040018b31000206e400c400180060064001802f0002358c6a68a5f166200ec1fe80f11aaa1ac4003845500160ee41c886110c26004447988990fa201cc2fb80bd054e039c23d8197006500460018001005e358c01d8d4d01e2355400580d319120e4435881670146168415e805d29121b5c67f831f066219fc34280251aca1d540d88323041213ec9418597003e0804007843d0876050c55583c92c41002e35880a30b422cc446a88db11da1f9c3e8884b00ba522436b8cff063e0cc434280251aca154c68d8147121202f452b8f1f054e01dc28e40079662015c6a24003805e1e3c01d8001000e000c59a85891aa2357c9a488a7286e2274645800b0252130c6ac890908f2347c0c983d50022351c06d8751125e10ac2698bb680234d2445388770859)))) (q (q (ReplayFast.packedGroup 5 0xf4a608042807b03bc03785a11b2900d601384190096001600682a9002a04dc19e8011068a00d40c294f918ea103c0024035802600a2008c011005309dc01a4027802a009c003c247000e0192013c419002a130c263802700190016002873b02a213ea013c00b1ed6017200fcd2d099e2e8a00ec2b7003a14644b382cf1486086c795401d809e086c550916c8027002cae8801f05a2004c10d82cf2075004600595d1194e058415a80108037019411d836f0eda00a200ac00d0552005400d8027007a007445d403d876604f437b86a70e760cf437b82430986015a00dc2a901ea1cf4182830d003622ec05f846480370a644f34015803600341548015003b0cf4327401b802a091c00680c100020aa405f831f003600749068ad5150e08c4052401b85521d3c52e920c802b00341548015004e22ec37b800d0552005401388bb0986006a013c3b704da09bc06c401b867a0ec42dc870d0dc6038408095bb0952059200ac00d05521cf41828759001a0aa439e830500ca099c00084191176329c353939d241a0dcc1bf80d0801b009409f834300190046792821b207500360128347001a0154012803d068e0c7c008867f0002006c2834011804a0d1c035800d808200f40128027063e0ce4008850700ca005405882491bfa003200ac25b04b24a1c11d807300290106005803d004a009c18f806506720d1c09b826d0022095c757804111e2445a020d18f0a0e096c00084c3005e08e4053807310a239b41a688951062314407d8c10807b00ec0128027007a002c0338f6a807b0194012802709860d1c19c87b704da09bc12b8051007a01ac0cc8044807b00940138eaf00020c7c02c803d03320b9c24c83fa807b002c2819116805f002c03a40158016018c02780532191002e15e8015001607740494015805e03ac01780150082253c02485bd007901060ee802f004a01b412c800b00820b9c012819900620ce403280f50f6e09b40288045aaa207f4011404183ba00bc012806d04b236b401e81990672071a01ec02500160b9a017c02f002b002c00a8113007a027200ac015004a0d0c0088047004a0d0c00083470a0e0c7c00582e70cfe006e2618e6d01f90056005801500362ac44d0803b081e46cc165906a807b002cb00402f8016580400a811304422ac200dc2b3011d0056005810d009e0b2c1598f2a8017019c0058113106e0774045400f857a2a6c0a7806880170054012800b008209dc00d802f0cca00f416682cb001d00f60868044805f005400d8025021a0774ae882cb021a0774038401b808209dc00a802500160c7c0ee802f06964bd439e801b0dee026c02a82fe805f) (ReplayFast.packedGroup 4 0x24137800f07a207fc079875515560044006875503de00e45558023009a51440194011a41a01344fd400f80ca00044c7876127424ec40078cd915120ccc1938cf6801f00044c7838313ee0ccc00c400b801610640328005084a0024003802512a6190c9bc8093011600bc0088cd90d6a003c06281e90532445a007c425000a4de403280090c86001c049802f0022336414080250352095c01f80e90a0e003c0394011800e0094000800d2d0e263c1c184d713ed003600081ab1505002600284250832130c00480010c8639b400680110cfe00ac8f080011cda08e4053885111da2f9405194a901320bec8a44011818e0d142ae400d8002016462440098016001487a400781c60002002c03b00071094002803100050016003800d00060aa400282510012556c0d181c5026e1a94261802311360084b0780c303b5002626384c300260172002c0c30009001e00680090006131c0c48007017e0aa407a82c9046e1192004c137000600341548419009600140118021022205e2002c0650e7a09b40ff814a8007009c0018251001a0aa400a833d0022001401480172ad2004a001c035017e009c1d98015001a0aa42638029000615a40048277015e117400f4003801a009c01a84c700520cf405f82a9002a00741a284ef04ee000c0548a2d070a)) (q (ReplayFast.packedGroup 2 0x1122001c1d70005000626381d70001003e12d802c801b0aa412d805e80170aa449840098552279a003c25b0fa900168368024800300240008007004900060028425001601944a9800103de091c321800926f2003c067810b003604cc3b093a102060032007c419084a00149bc800b00ca07bc12882470c86) (q (ReplayFast.packedGroup 1 0xc00681c926f2254cb02800f028200240038125018e3cfc4b1800b048e1c741b74005884a000401b800303924de40029611001e001c20c8a2b0a06) (ReplayFast.packedGroup 0 0xec2118001006210940028001006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33544 : (runProg 6 (evenMask 217) (s33544,get4 s33544 0) p33544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h46 h72 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R Z6972 u34 34),(R u1 Z3 1)⟩,⟨Z961,(R Z4396 u106 106),(R Z7683 u46 46),Z961⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R Z5231 u84 84) u112 112),(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,⟨(R u86 Z2783 86),(R (R Z6132 u34 34) u74 74),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z164,Z3697,(R (R Z7114 u46 46) u74 74),Z164⟩,⟨Z1235,(R Z4576 u112 112),Z7852,Z1235⟩,⟨Z2090,(R Z5447 u106 106),Z2090,Z2090⟩,⟨Z2966,(R Z6409 u34 34),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),Z3876,Z7237,(R u65 Z449 65)⟩,⟨Z1366,(R (R Z4806 u72 72) u106 106),Z1366,Z1366⟩,⟨(R (R Z2399 u102 102) u106 106),Z5605,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3124,Z6702,Z3124,Z3124⟩⟩,⟨⟨Z712,Z4186,Z7369,Z712⟩,⟨Z1513,(R Z5108 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2623 113),(R Z5824 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3265 63),(R Z6825 u46 46),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3553,Z7008,(R u65 Z26 65)⟩,⟨Z986,(R Z4444 u106 106),(R Z7722 u94 94),Z986⟩,⟨(R u108 Z1859 108),(R Z5253 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2840 127),(R Z6162 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R Z7137 u74 74),(R u65 Z226 65)⟩,⟨Z1283,(R Z4672 u106 106),Z1283,Z1283⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z5506,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3009,(R Z6504 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3984 u72 72) u84 84),(R Z7261 u46 46),(R u15 Z531 15)⟩,⟨Z1395,(R Z4838 u72 72),Z1395,Z1395⟩,⟨(R u49 Z2511 49),Z5662,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3165 127),Z6728,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4210 u84 84),(R Z7447 u34 34),(R u79 Z745 79)⟩,⟨Z1606,(R Z5131 u106 106),Z1606,Z1606⟩,⟨Z2665,(R Z5871 u112 112),Z2665,Z2665⟩,⟨(R Z3316 u112 112),(R Z6847 u34 34),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3598,(R (R Z7042 u74 74) u94 94),(R u65 Z64 65)⟩,⟨(R u86 Z1057 86),Z4496,(R Z7747 u34 34),(R u86 Z1057 86)⟩,⟨(R Z1918 u102 102),(R Z5275 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2886,Z6226,Z2886,Z2886⟩⟩,⟨⟨(R u86 Z281 86),Z3793,(R Z7172 u74 74),(R u86 Z281 86)⟩,⟨Z1300,(R Z4720 u112 112),Z1300,Z1300⟩,⟨(R u108 Z2276 108),Z5530,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3051 127),(R Z6559 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4030 u72 72),(R Z7296 u94 94),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u76 Z1430 76),(R (R Z4888 u72 72) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2536 113),Z5715,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3215,Z6749,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z767 15),(R Z4246 u84 84),(R Z7594 u34 34),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5168 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u84 84),(R Z6015 u46 46),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3357,(R Z6884 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R Z7079 u74 74),(R u65 Z117 65)⟩,⟨(R Z1151 u24 24),(R Z4538 u112 112),Z7795,(R Z1151 u24 24)⟩,⟨(R u104 Z2009 104),(R Z5310 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2926 49),Z6258,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z364,Z3847,(R Z7216 u94 94),Z364⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z4769 u72 72) u84 84),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2330,(R (R Z5568 u106 106) u112 112),Z2330,Z2330⟩,⟨(R Z3097 u44 44),Z6598,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4140,Z7340,(R u79 Z659 79)⟩,⟨Z1490,(R Z5070 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2572 113),(R Z5747 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),(R Z6775 u46 46),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z879,Z4348,(R (R Z7633 u34 34) u94 94),Z879⟩,⟨Z1788,(R Z5211 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z6064 u34 34),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,Z6911,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3510,(R Z6986 u94 94),(R u1 Z7 1)⟩,⟨(R Z965 u84 84),(R Z4408 u112 112),(R (R Z7689 u34 34) u94 94),(R Z965 u84 84)⟩,⟨(R u104 Z1845 104),(R Z5235 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u86 Z2794 86),(R Z6137 u74 74),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u76 Z176 76),Z3706,(R (R Z7119 u74 74) u94 94),(R u76 Z176 76)⟩,⟨Z1257,Z4632,Z1257,Z1257⟩,⟨Z2105,(R Z5460 u112 112),Z2105,Z2105⟩,⟨Z2981,Z6416,Z2981,Z2981⟩⟩,⟨⟨Z466,Z3881,(R (R Z7244 u46 46) u94 94),Z466⟩,⟨Z1371,(R Z4811 u72 72),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3128 63),Z6710,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4195 u84 84),Z7385,(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1522 u22 22),Z5112,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2634 113),(R Z5844 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3269 63),(R (R Z6829 u34 34) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,(R Z7023 u46 46),(R u65 Z30 65)⟩,⟨(R Z995 u24 24),(R Z4456 u112 112),(R Z7731 u94 94),(R Z995 u24 24)⟩,⟨(R u108 Z1864 108),(R Z5257 u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z2849 127),Z6172,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R Z7144 u74 74),(R u65 Z237 65)⟩,⟨Z1288,Z4684,Z1288,Z1288⟩,⟨Z2203,(R Z5514 u106 106),Z2203,Z2203⟩,⟨(R Z3015 u106 106),(R Z6534 u34 34),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z3996 u72 72),Z7269,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,(R Z4851 u72 72),Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R (R Z5689 u106 106) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3186,(R Z6733 u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z749 79),(R Z4224 u84 84),(R Z7452 u34 34),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),Z5137,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2670,(R Z5960 u74 74),Z2670,Z2670⟩,⟨Z3320,Z6855,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3604,(R (R Z7049 u46 46) u74 74),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4504,(R (R Z7763 u34 34) u46 46),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1923,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6232,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3800,(R Z7177 u94 94),(R u15 Z302 15)⟩,⟨Z1304,Z4728,Z1304,Z1304⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R Z5535 u106 106),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u127 Z3062 127),(R Z6564 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4038 u72 72),Z7304,(R u15 Z622 15)⟩,⟨(R u76 Z1439 76),(R (R Z4900 u72 72) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2540 113),(R Z5732 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3225 u94 94),(R Z6754 u34 34),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4252 u84 84),Z7599,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1754,(R Z5175 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2701 49),Z6023,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3392,(R (R Z6890 u74 74) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R (R Z7097 u34 34) u74 74),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),Z4545,Z7806,(R u88 Z1158 88)⟩,⟨(R u104 Z2062 104),Z5420,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2932 49),(R Z6278 u46 46),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3858,Z7221,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z4773 u72 72) u84 84),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2340,(R Z5581 u112 112),Z2340,Z2340⟩,⟨(R u108 Z3105 108),(R Z6615 u46 46),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z676,Z4147,(R (R Z7349 u46 46) u94 94),Z676⟩,⟨(R Z1494 u94 94),Z5090,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2576 113),Z5751,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3252 127),(R Z6783 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z888,(R Z4356 u112 112),(R Z7643 u34 34),Z888⟩,⟨Z1797,(R Z5217 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2745 113),Z6091,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3458,Z6917,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R Z6995 u34 34),(R u1 Z18 1)⟩,⟨Z972,Z4416,(R (R Z7695 u34 34) u94 94),Z972⟩,⟨(R u104 Z1850 104),(R (R Z5243 u84 84) u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2808 63),(R Z6147 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R (R Z7126 u74 74) u94 94),(R u1 Z195 1)⟩,⟨Z1262,Z4640,Z1262,Z1262⟩,⟨Z2122,(R Z5488 u106 106),Z2122,Z2122⟩,⟨Z2989,(R Z6455 u34 34),Z2989,Z2989⟩⟩,⟨⟨(R Z480 u12 12),Z3885,(R Z7248 u34 34),(R Z480 u12 12)⟩,⟨Z1382,(R (R Z4819 u72 72) u106 106),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5639 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3140 63),Z6715,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4199 u84 84),Z7396,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5116,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R Z5850 u106 106),Z2647,Z2647⟩,⟨(R u63 Z3273 63),(R Z6836 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7031 u46 46),Z35⟩,⟨Z1038,Z4466,(R (R Z7737 u34 34) u46 46),Z1038⟩,⟨(R u38 Z1875 38),(R Z5262 u84 84),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2859,(R Z6194 u34 34),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3763,(R Z7150 u74 74),Z247⟩,⟨Z1292,(R Z4696 u112 112),Z1292,Z1292⟩,⟨(R Z2212 u44 44),Z5521,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6539 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4004 u72 72),Z7281,(R u79 Z557 79)⟩,⟨Z1409,(R (R Z4855 u72 72) u112 112),Z1409,Z1409⟩,⟨(R u113 Z2528 113),(R Z5703 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3200 u46 46),(R (R Z6738 u34 34) u74 74),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4236 u84 84),(R (R Z7578 u34 34) u94 94),(R u79 Z753 79)⟩,⟨(R u88 Z1649 88),Z5142,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2679,(R Z5988 u94 94),Z2679,Z2679⟩,⟨Z3325,Z6871,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R Z7055 u74 74),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4516,(R Z7767 u34 34),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R Z5299 u84 84) u112 112),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6244,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7182,(R u15 Z320 15)⟩,⟨Z1308,(R Z4753 u72 72),Z1308,Z1308⟩,⟨(R Z2316 u46 46),Z5539,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3073,Z6571,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z634 15),(R Z4046 u72 72),(R Z7322 u34 34),(R u15 Z634 15)⟩,⟨Z1453,(R Z5061 u84 84),Z1453,Z1453⟩,⟨(R u49 Z2545 49),(R Z5736 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3229 u94 94),Z6761,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4320,Z7609,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5183 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2712 49),Z6028,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3397,(R Z6895 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7104 u74 74),Z141⟩,⟨(R u88 Z1165 88),Z4549,Z7817,(R u88 Z1165 88)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),Z5429,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112)⟩,⟨(R u113 Z2947 113),Z6292,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,Z7226,(R u1 Z415 1)⟩,⟨Z1349,(R (R Z4778 u72 72) u84 84),Z1349,Z1349⟩,⟨Z2344,Z5585,Z2344,Z2344⟩,⟨Z3110,Z6627,Z3110,Z3110⟩⟩,⟨⟨Z688,Z4168,(R Z7354 u34 34),Z688⟩,⟨Z1499,Z5099,Z1499,Z1499⟩,⟨(R u49 Z2595 49),(R (R Z5770 u106 106) u112 112),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3256 127),Z6812,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u86 Z909 86),Z4366,(R Z7649 u34 34),(R u86 Z909 86)⟩,⟨Z1809,(R Z5221 u84 84),Z1809,Z1809⟩,⟨(R u38 Z2756 38),(R Z6102 u74 74),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3467,(R Z6922 u34 34),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R Z7000 u34 34),(R u65 Z22 65)⟩,⟨Z979,Z4426,(R Z7706 u94 94),Z979⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5247 u84 84),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u63 Z2821 63),(R Z6158 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3722,(R (R (R Z7133 u34 34) u46 46) u74 74),(R u1 Z211 1)⟩,⟨Z1273,(R Z4656 u106 106),Z1273,Z1273⟩,⟨(R Z2133 u106 106),(R Z5493 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2998,(R (R Z6494 u34 34) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z512,(R Z3946 u106 106),(R Z7254 u34 34),Z512⟩,⟨Z1390,(R Z4825 u72 72),Z1390,Z1390⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5656 u106 106),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3154 127),(R Z6721 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4204 u84 84),(R (R Z7434 u34 34) u94 94),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5125,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2656,(R Z5857 u112 112),Z2656,Z2656⟩,⟨(R u127 Z3294 127),(R Z6842 u34 34),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,Z7036,(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),Z4476,(R Z7742 u34 34),(R Z1048 u22 22)⟩,⟨Z1897,(R Z5266 u84 84),Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u40 40),Z6203,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3769,(R (R Z7167 u46 46) u74 74),Z258⟩,⟨Z1296,Z4708,Z1296,Z1296⟩,⟨(R u108 Z2219 108),Z5526,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),(R (R Z6554 u34 34) u46 46),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4008 u72 72),Z7291,(R u76 Z608 76)⟩,⟨(R u76 Z1423 76),(R (R Z4864 u72 72) u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2532 113),(R Z5710 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3208,(R Z6745 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4240 u84 84) u112 112),(R Z7588 u34 34),(R u15 Z760 15)⟩,⟨Z1659,Z5147,Z1659,Z1659⟩,⟨Z2687,Z5996,Z2687,Z2687⟩,⟨Z3341,(R Z6880 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R (R Z7064 u46 46) u74 74),(R u1 Z103 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4530,Z7786,(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2002 u40 40),(R Z5305 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6252 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,Z7187,(R u79 Z344 79)⟩,⟨Z1316,(R (R Z4761 u72 72) u106 106),Z1316,Z1316⟩,⟨Z2321,Z5549,Z2321,Z2321⟩,⟨Z3093,(R Z6588 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z648 79),Z4130,Z7330,(R u79 Z648 79)⟩,⟨Z1465,(R (R Z5066 u84 84) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2568 113),Z5741,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3237 63),Z6767,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4328,Z7621,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1773,Z5192,Z1773,Z1773⟩,⟨(R u49 Z2719 49),Z6038,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3417,(R Z6900 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z154,Z3682,(R (R Z7108 u34 34) u74 74),Z154⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4561 u106 106),Z7842,(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2084,(R Z5439 u112 112),Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R Z6312 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3868,Z7230,(R u1 Z424 1)⟩,⟨Z1357,(R (R Z4782 u72 72) u84 84),Z1357,Z1357⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5598,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u108 Z3114 108),Z6667,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4176 u112 112),(R Z7360 u34 34),(R Z695 u46 46)⟩,⟨Z1506,Z5103,Z1506,Z1506⟩,⟨(R u49 Z2609 49),(R Z5779 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3260 127),(R Z6818 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z934,Z4376,Z7659,Z934⟩,⟨Z1815,(R Z5225 u84 84),Z1815,Z1815⟩,⟨(R u38 Z2767 38),(R Z6124 u74 74),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3493,Z6931,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6979,(R u1 Z4 1)⟩,⟨Z962,Z4402,(R Z7684 u46 46),Z962⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),(R Z5232 u84 84),(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨(R u86 Z2788 86),(R Z6133 u74 74),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z165 u12 12),Z3699,(R Z7116 u74 74),(R Z165 u12 12)⟩,⟨Z1236,Z4584,Z1236,Z1236⟩,⟨Z2099,(R Z5450 u112 112),Z2099,Z2099⟩,⟨Z2968,(R Z6410 u34 34),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R (R Z7238 u34 34) u94 94),(R u65 Z450 65)⟩,⟨Z1367,(R Z4807 u72 72),Z1367,Z1367⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5606,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3125 63),Z6703,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4188,Z7371,(R (R Z718 u74 74) u94 94)⟩,⟨Z1516,Z5109,Z1516,Z1516⟩,⟨(R u113 Z2624 113),(R Z5828 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3266 63),Z6826,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3555,Z7010,(R u65 Z27 65)⟩,⟨Z990,Z4450,(R (R Z7727 u46 46) u94 94),Z990⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5254 u84 84) u112 112),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u127 Z2841 127),(R Z6163 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R (R Z7141 u46 46) u74 74),(R u65 Z227 65)⟩,⟨Z1285,Z4674,Z1285,Z1285⟩,⟨(R (R Z2159 u44 44) u46 46),Z5508,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3012 u106 106),(R Z6512 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z536 u12 12),(R Z3990 u72 72),Z7263,(R Z536 u12 12)⟩,⟨Z1396,(R Z4847 u72 72),Z1396,Z1396⟩,⟨(R u49 Z2514 49),(R Z5668 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3166 127),Z6730,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4211 u84 84),(R (R Z7449 u34 34) u46 46),(R u79 Z746 79)⟩,⟨Z1618,(R Z5134 u112 112),Z1618,Z1618⟩,⟨Z2666,(R Z5915 u34 34),Z2666,Z2666⟩,⟨Z3317,Z6848,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R (R Z7043 u34 34) u74 74),(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),(R Z4498 u112 112),(R (R Z7755 u34 34) u46 46),(R u86 Z1058 86)⟩,⟨(R Z1919 u102 102),(R Z5276 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2889 88),Z6227,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u86 Z290 86),Z3794,Z7173,(R u86 Z290 86)⟩,⟨Z1301,Z4722,Z1301,Z1301⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5531,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u127 Z3056 127),(R Z6560 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,(R Z4032 u72 72),(R Z7297 u34 34),Z618⟩,⟨(R u76 Z1432 76),(R (R Z4890 u72 72) u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2537 113),Z5716,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3217,Z6751,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z768 15),(R Z4247 u84 84),(R Z7595 u34 34),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5170,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u84 84),Z6018,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3359,(R Z6885 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z7080 u74 74),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),(R Z4540 u112 112),Z7796,(R Z1153 u24 24)⟩,⟨(R u104 Z2010 104),(R Z5311 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2927 49),Z6260,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3848,(R Z7217 u34 34),(R Z375 u40 40)⟩,⟨(R Z1336 u94 94),(R (R Z4770 u72 72) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2331,(R Z5569 u106 106),Z2331,Z2331⟩,⟨Z3099,Z6599,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z660 79),Z4144,Z7342,(R u79 Z660 79)⟩,⟨Z1491,(R Z5071 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2573 113),(R Z5748 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3249 127),Z6776,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4350,(R (R Z7639 u46 46) u94 94),(R Z885 u22 22)⟩,⟨Z1789,(R Z5212 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z6067,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3454,Z6914,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3515,(R Z6991 u94 94),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z4410,(R (R Z7691 u34 34) u94 94),(R Z966 u84 84)⟩,⟨(R u108 Z1846 108),(R Z5236 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u86 Z2797 86),(R Z6138 u74 74),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u76 Z182 76),Z3708,(R (R Z7120 u74 74) u94 94),(R u76 Z182 76)⟩,⟨Z1259,(R Z4633 u112 112),Z1259,Z1259⟩,⟨Z2107,Z5462,Z2107,Z2107⟩,⟨Z2984,Z6442,Z2984,Z2984⟩⟩,⟨⟨Z469,Z3882,(R Z7245 u94 94),Z469⟩,⟨Z1375,(R Z4812 u72 72),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5634 u106 106) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3136 63),Z6711,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4196 u84 84),Z7386,(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1525 u22 22),Z5113,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2635 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3270 63),(R Z6831 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,Z7024,(R u65 Z31 65)⟩,⟨(R Z996 u24 24),Z4458,(R Z7732 u94 94),(R Z996 u24 24)⟩,⟨Z1871,(R Z5258 u84 84),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6184,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R Z7146 u74 74),(R u65 Z238 65)⟩,⟨Z1289,Z4692,Z1289,Z1289⟩,⟨Z2204,(R Z5517 u112 112),Z2204,Z2204⟩,⟨(R Z3016 u106 106),(R Z6535 u34 34),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z3998 u72 72),Z7270,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,(R (R Z4852 u72 72) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2525 113),(R Z5690 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3190,(R Z6735 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4228 u84 84) u106 106),(R Z7567 u94 94),(R u79 Z750 79)⟩,⟨Z1629,Z5138,Z1629,Z1629⟩,⟨Z2671,Z5964,Z2671,Z2671⟩,⟨Z3321,Z6860,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3613,(R Z7050 u74 74),(R Z87 u74 74)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4506,(R (R Z7764 u34 34) u46 46),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u38 Z1934 38),(R (R Z5295 u84 84) u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u104 Z2897 104),Z6234,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3810,(R Z7178 u34 34),(R u15 Z305 15)⟩,⟨Z1305,Z4730,Z1305,Z1305⟩,⟨Z2295,Z5536,Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R Z6566 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4040 u72 72),Z7305,(R u15 Z630 15)⟩,⟨(R Z1442 u84 84),(R Z5058 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2541,(R Z5733 u106 106),Z2541,Z2541⟩,⟨(R Z3226 u94 94),Z6756,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z811,Z4314,(R Z7601 u46 46),Z811⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5176 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2705 49),Z6025,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3393,(R (R Z6891 u34 34) u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R Z7098 u74 74),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),Z4546,Z7807,(R u88 Z1159 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5424 u106 106),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u113 Z2940 113),Z6282,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3859,(R Z7223 u46 46),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,(R (R Z4774 u72 72) u84 84),Z1341,Z1341⟩,⟨Z2341,(R Z5582 u112 112),Z2341,Z2341⟩,⟨(R u108 Z3107 108),Z6618,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z682,Z4148,(R Z7350 u94 94),Z682⟩,⟨(R Z1495 u94 94),Z5091,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2577 113),Z5752,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3253 127),Z6790,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z889 u22 22),Z4358,(R Z7644 u34 34),(R Z889 u22 22)⟩,⟨Z1798,(R (R Z5218 u84 84) u112 112),Z1798,Z1798⟩,⟨Z2750,Z6092,Z2750,Z2750⟩,⟨Z3460,Z6919,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R (R Z6997 u34 34) u46 46),(R u65 Z19 65)⟩,⟨Z973,Z4420,(R (R Z7696 u34 34) u94 94),Z973⟩,⟨(R u104 Z1851 104),(R Z5244 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2811 63),(R (R Z6155 u46 46) u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3718,(R (R Z7127 u74 74) u94 94),(R u1 Z199 1)⟩,⟨Z1264,Z4644,Z1264,Z1264⟩,⟨Z2128,(R (R Z5490 u106 106) u112 112),Z2128,Z2128⟩,⟨Z2990,(R Z6456 u34 34),Z2990,Z2990⟩⟩,⟨⟨(R Z481 u12 12),Z3886,(R Z7249 u34 34),(R Z481 u12 12)⟩,⟨Z1383,(R (R Z4822 u72 72) u112 112),Z1383,Z1383⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5648 u112 112),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3151 127),Z6716,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4200 u84 84),(R Z7413 u34 34),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5117,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,(R Z5851 u106 106),Z2652,Z2652⟩,⟨(R u63 Z3274 63),(R Z6837 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,(R Z7033 u46 46),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),Z4468,(R Z7738 u34 34),(R Z1044 u22 22)⟩,⟨(R u38 Z1879 38),(R Z5263 u84 84),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2860,(R Z6195 u34 34),Z2860,Z2860⟩⟩,⟨⟨Z249,Z3764,(R Z7151 u74 74),Z249⟩,⟨Z1293,Z4700,Z1293,Z1293⟩,⟨(R Z2214 u44 44),Z5522,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6546 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4005 u72 72),(R Z7287 u46 46),(R u76 Z599 76)⟩,⟨Z1412,(R Z4856 u72 72),Z1412,Z1412⟩,⟨(R u113 Z2529 113),(R Z5704 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3201 u46 46),(R Z6739 u74 74),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4237 u84 84) u112 112),(R Z7579 u94 94),(R u79 Z754 79)⟩,⟨(R u88 Z1650 88),(R Z5144 u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2681,(R Z5990 u34 34),Z2681,Z2681⟩,⟨Z3327,Z6872,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R Z7057 u74 74) u94 94),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4524,(R Z7768 u34 34),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R (R u38 (R Z1950 u34 34) 38) u40 40) u46 46),(R Z5300 u84 84),(R (R (R u38 (R Z1950 u34 34) 38) u40 40) u46 46),(R (R (R u38 (R Z1950 u34 34) 38) u40 40) u46 46)⟩,⟨(R u104 Z2902 104),Z6246,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,(R Z7184 u46 46),(R u79 Z340 79)⟩,⟨Z1310,(R Z4754 u72 72),Z1310,Z1310⟩,⟨(R Z2317 u46 46),Z5540,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3082,Z6579,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z645 79),(R Z4122 u84 84),Z7324,(R u79 Z645 79)⟩,⟨Z1455,(R Z5062 u84 84),Z1455,Z1455⟩,⟨(R u49 Z2546 49),(R Z5737 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3232 63),Z6762,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4322,Z7611,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5187 u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2713 49),(R Z6031 u74 74),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3399,(R (R Z6897 u46 46) u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z147,Z3675,(R Z7105 u74 74),Z147⟩,⟨Z1167,Z4550,(R Z7837 u46 46),Z1167⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u112 112),Z5430,(R (R u104 (R Z2081 u72 72) 104) u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112)⟩,⟨(R u113 Z2952 113),(R Z6308 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3863,(R Z7227 u94 94),(R u1 Z420 1)⟩,⟨Z1350,(R (R Z4779 u72 72) u84 84),Z1350,Z1350⟩,⟨Z2345,Z5586,Z2345,Z2345⟩,⟨(R u108 Z3111 108),(R Z6660 u46 46),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z692,Z4170,(R Z7356 u34 34),Z692⟩,⟨Z1501,Z5100,Z1501,Z1501⟩,⟨(R u49 Z2596 49),(R Z5771 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3257 127),(R Z6814 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z914 u84 84),Z4368,(R Z7650 u34 34),(R Z914 u84 84)⟩,⟨Z1812,(R Z5222 u84 84),Z1812,Z1812⟩,⟨(R u38 Z2761 38),(R Z6104 u74 74),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3488,Z6923,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7003,(R u65 Z23 65)⟩,⟨Z980,Z4432,(R Z7711 u94 94),Z980⟩,⟨(R u104 Z1856 104),(R Z5248 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2826 63),(R Z6159 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3724,(R (R Z7134 u34 34) u74 74),(R u1 Z213 1)⟩,⟨Z1274,(R (R Z4660 u106 106) u112 112),Z1274,Z1274⟩,⟨(R Z2134 u106 106),(R Z5503 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3002,(R (R Z6495 u34 34) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z524 15),(R Z3978 u72 72),(R Z7255 u34 34),(R u15 Z524 15)⟩,⟨Z1392,(R Z4827 u72 72),Z1392,Z1392⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5659 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3162 127),Z6722,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4206 u84 84),(R Z7441 u94 94),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5126,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,(R Z5858 u112 112),Z2658,Z2658⟩,⟨(R u127 Z3295 127),(R (R Z6844 u34 34) u46 46),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7037 u74 74),(R u1 Z41 1)⟩,⟨(R u86 Z1051 86),Z4484,(R (R Z7744 u34 34) u46 46),(R u86 Z1051 86)⟩,⟨Z1911,(R Z5267 u84 84),Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),Z6211,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z260 38),Z3771,(R (R Z7168 u46 46) u74 74),(R u38 Z260 38)⟩,⟨Z1297,(R Z4712 u112 112),Z1297,Z1297⟩,⟨(R u108 Z2223 108),Z5527,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),(R (R Z6555 u34 34) u46 46),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4018 u72 72),Z7292,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1424,(R (R Z4879 u72 72) u112 112),Z1424,Z1424⟩,⟨(R u113 Z2533 113),Z5711,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3209,(R Z6746 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),(R Z4242 u84 84),(R Z7589 u34 34),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5153 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2694,Z5999,Z2694,Z2694⟩,⟨Z3351,Z6881,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z7065 u74 74),(R u1 Z104 1)⟩,⟨Z1129,Z4534,(R Z7791 u46 46),Z1129⟩,⟨(R u104 Z2004 104),(R (R Z5307 u84 84) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R Z6254 u34 34),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3831,Z7190,(R u79 Z346 79)⟩,⟨Z1318,(R (R Z4764 u72 72) u112 112),Z1318,Z1318⟩,⟨Z2326,Z5550,Z2326,Z2326⟩,⟨(R Z3094 u44 44),Z6594,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4132,Z7331,(R u79 Z656 79)⟩,⟨Z1470,(R Z5067 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2569 113),(R Z5743 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3238 63),(R Z6768 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4340,(R Z7627 u46 46),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1774,(R Z5208 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2727 113),Z6040,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3418,Z6901,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3684,(R Z7109 u74 74),Z160⟩,⟨(R u88 Z1217 88),(R Z4564 u106 106),(R Z7849 u46 46),(R u88 Z1217 88)⟩,⟨Z2086,Z5440,Z2086,Z2086⟩,⟨(R u113 Z2958 113),Z6316,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3873,(R Z7234 u46 46),(R u1 Z426 1)⟩,⟨Z1362,(R (R Z4783 u72 72) u84 84),Z1362,Z1362⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z5601 u106 106),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u108 Z3116 108),(R Z6691 u46 46),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z696 u46 46),Z4178,(R Z7361 u34 34),(R Z696 u46 46)⟩,⟨Z1507,Z5104,Z1507,Z1507⟩,⟨(R u49 Z2610 49),(R Z5784 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3261 127),(R Z6819 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z940,Z4378,Z7666,Z940⟩,⟨Z1817,(R (R Z5228 u84 84) u106 106),Z1817,Z1817⟩,⟨(R u38 Z2770 38),(R (R Z6128 u74 74) u94 94),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3495,(R Z6936 u34 34),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z6980,(R u1 Z5 1)⟩,⟨Z963,Z4404,Z7686,Z963⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5233 u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2790,(R Z6134 u74 74),Z2790,Z2790⟩⟩,⟨⟨(R Z166 u12 12),Z3703,(R Z7117 u74 74),(R Z166 u12 12)⟩,⟨Z1248,(R Z4624 u106 106),Z1248,Z1248⟩,⟨Z2102,Z5454,Z2102,Z2102⟩,⟨Z2977,(R Z6411 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R Z7239 u94 94),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z4809 u72 72) u112 112),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5613 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3126 63),Z6704,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4193 u84 84),Z7375,(R (R Z720 u74 74) u94 94)⟩,⟨Z1519,Z5110,Z1519,Z1519⟩,⟨(R u113 Z2632 113),(R Z5840 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3267 63),Z6827,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,Z7013,(R u65 Z28 65)⟩,⟨(R Z992 u24 24),Z4452,(R (R Z7729 u46 46) u94 94),(R Z992 u24 24)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5255 u84 84),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u127 Z2846 127),(R Z6168 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R Z7142 u74 74),(R u65 Z232 65)⟩,⟨Z1286,Z4676,Z1286,Z1286⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),Z5509,(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3013,(R Z6528 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z3992 u72 72),Z7264,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,(R Z4848 u72 72),Z1398,Z1398⟩,⟨(R u49 Z2515 49),Z5670,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3175,(R Z6731 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z747 79),(R Z4212 u84 84),(R Z7450 u34 34),(R u79 Z747 79)⟩,⟨Z1619,Z5135,Z1619,Z1619⟩,⟨Z2667,Z5955,Z2667,Z2667⟩,⟨Z3318,(R Z6852 u46 46),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R Z7044 u74 74),(R u65 Z67 65)⟩,⟨Z1075,(R Z4500 u112 112),(R Z7756 u34 34),Z1075⟩,⟨(R Z1920 u102 102),(R (R Z5288 u84 84) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2891 104),Z6230,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3795,Z7175,(R (R Z295 u72 72) u102 102)⟩,⟨Z1302,Z4724,Z1302,Z1302⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5532,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3057 127),(R Z6562 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4034 u72 72) u112 112),Z7299,(R u15 Z619 15)⟩,⟨Z1433,(R (R Z4894 u72 72) u112 112),Z1433,Z1433⟩,⟨(R u113 Z2538 113),(R Z5728 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3220,Z6752,Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4248 u84 84),(R Z7596 u34 34),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u84 84),Z6019,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3375,(R Z6888 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R Z7095 u74 74),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),Z4542,(R Z7804 u46 46),(R Z1154 u24 24)⟩,⟨(R u104 Z2013 104),(R Z5312 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2929 49),Z6270,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3849,Z7218,(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z4771 u72 72) u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2338,(R Z5571 u106 106),Z2338,Z2338⟩,⟨(R u108 Z3100 108),Z6600,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z669,Z4145,(R (R Z7343 u34 34) u94 94),Z669⟩,⟨Z1492,(R Z5072 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2574 113),(R Z5749 u112 112),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3250 127),Z6777,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4352,(R Z7640 u94 94),(R Z886 u22 22)⟩,⟨Z1791,(R Z5214 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6068,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3455,Z6915,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R Z6992 u34 34),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),Z4412,(R (R (R Z7693 u34 34) u46 46) u94 94),(R Z967 u84 84)⟩,⟨Z1847,(R Z5237 u84 84),Z1847,Z1847⟩,⟨(R Z2800 u102 102),(R Z6139 u74 74),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3710,(R (R (R Z7124 u46 46) u74 74) u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨Z1260,(R Z4635 u112 112),Z1260,Z1260⟩,⟨Z2108,(R Z5466 u106 106),Z2108,Z2108⟩,⟨Z2986,(R Z6452 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z477,Z3883,(R Z7246 u94 94),Z477⟩,⟨Z1376,(R Z4814 u72 72),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5635 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3137 63),(R Z6713 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4197 u84 84),(R Z7392 u46 46),(R u15 Z726 15)⟩,⟨(R Z1526 u22 22),Z5114,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2636 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3271 63),(R Z6833 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7025,(R u65 Z32 65)⟩,⟨Z1023,Z4460,(R Z7733 u34 34),Z1023⟩,⟨(R u38 Z1873 38),(R Z5260 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2852 127),Z6188,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R (R Z7148 u46 46) u74 74),(R u65 Z239 65)⟩,⟨Z1290,(R Z4693 u112 112),Z1290,Z1290⟩,⟨(R Z2210 u44 44),Z5519,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3017 u106 106),(R Z6536 u34 34),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4000 u72 72),Z7271,(R u79 Z550 79)⟩,⟨Z1405,(R Z4853 u72 72),Z1405,Z1405⟩,⟨(R u113 Z2526 113),(R Z5692 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3195,(R Z6736 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z751 79),(R Z4232 u84 84),(R Z7568 u34 34),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),Z5140,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2673,Z5966,Z2673,Z2673⟩,⟨Z3323,Z6862,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7051 u74 74),Z88⟩,⟨(R u86 Z1108 86),Z4508,(R (R Z7765 u34 34) u46 46),(R u86 Z1108 86)⟩,⟨(R (R (R u38 (R Z1945 u34 34) 38) u40 40) u46 46),(R (R Z5296 u84 84) u106 106),(R (R (R u38 (R Z1945 u34 34) 38) u40 40) u46 46),(R (R (R u38 (R Z1945 u34 34) 38) u40 40) u46 46)⟩,⟨(R u88 Z2898 88),Z6242,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3813,Z7179,(R u15 Z308 15)⟩,⟨Z1306,Z4732,Z1306,Z1306⟩,⟨Z2312,Z5537,Z2312,Z2312⟩,⟨Z3068,(R Z6567 u34 34),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z632 15),(R Z4042 u72 72),Z7320,(R u15 Z632 15)⟩,⟨Z1447,(R Z5059 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R (R Z5734 u106 106) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3227 u94 94),Z6758,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4316,Z7604,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5177 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2706 49),Z6026,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3394,(R Z6892 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R Z7099 u74 74),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),Z4547,(R Z7812 u46 46),(R u88 Z1161 88)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R Z5427 u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112)⟩,⟨(R u113 Z2943 113),Z6286,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3860,Z7224,Z406⟩,⟨Z1343,(R (R Z4776 u72 72) u84 84),Z1343,Z1343⟩,⟨Z2342,(R Z5583 u112 112),Z2342,Z2342⟩,⟨Z3108,Z6619,Z3108,Z3108⟩⟩,⟨⟨Z683,Z4152,(R Z7352 u94 94),Z683⟩,⟨(R Z1496 u94 94),(R Z5095 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2593,Z5762,Z2593,Z2593⟩,⟨(R u127 Z3254 127),(R Z6808 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u86 Z907 86),Z4362,(R Z7646 u34 34),(R u86 Z907 86)⟩,⟨Z1800,(R Z5219 u84 84),Z1800,Z1800⟩,⟨Z2753,Z6094,Z2753,Z2753⟩,⟨Z3464,Z6920,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z6998 u34 34),(R u65 Z20 65)⟩,⟨Z974,Z4422,(R Z7702 u94 94),Z974⟩,⟨(R u108 Z1852 108),(R Z5245 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2814 63),(R (R Z6156 u46 46) u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R (R Z7128 u34 34) u74 74),(R u1 Z200 1)⟩,⟨Z1265,Z4648,Z1265,Z1265⟩,⟨(R Z2130 u106 106),(R Z5491 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2992,Z6460,Z2992,Z2992⟩⟩,⟨⟨(R Z483 u12 12),(R Z3906 u84 84),(R Z7251 u34 34),(R Z483 u12 12)⟩,⟨Z1388,(R Z4823 u72 72),Z1388,Z1388⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z5652,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3152 127),Z6719,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4201 u84 84),(R Z7424 u34 34),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5120 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2653,(R Z5852 u106 106),Z2653,Z2653⟩,⟨(R u127 Z3291 127),(R Z6838 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z7034,(R u1 Z37 1)⟩,⟨(R Z1045 u22 22),Z4470,(R Z7739 u34 34),(R Z1045 u22 22)⟩,⟨(R u38 Z1880 38),(R (R Z5264 u84 84) u112 112),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2870,(R Z6196 u34 34),Z2870,Z2870⟩⟩,⟨⟨(R u38 Z251 38),Z3765,(R Z7160 u74 74),(R u38 Z251 38)⟩,⟨Z1294,Z4704,Z1294,Z1294⟩,⟨(R u108 Z2217 108),Z5524,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3031 63),(R Z6547 u34 34),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4006 u72 72),(R Z7289 u46 46),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1418 u12 12),(R Z4857 u72 72),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2530 113),Z5707,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3202 u46 46),(R Z6740 u74 74),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4238 u84 84) u112 112),(R Z7585 u94 94),(R u79 Z757 79)⟩,⟨(R u88 Z1652 88),Z5145,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2684,(R Z5991 u34 34),Z2684,Z2684⟩,⟨Z3328,Z6873,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R Z7058 u34 34) u74 74),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4526 u106 106),Z7784,(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1977,(R (R Z5303 u84 84) u112 112),Z1977,Z1977⟩,⟨(R u88 Z2903 88),Z6248,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,Z7185,(R u79 Z341 79)⟩,⟨Z1311,(R Z4756 u72 72),Z1311,Z1311⟩,⟨(R Z2318 u46 46),Z5541,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3086,Z6580,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),(R Z4123 u84 84),(R Z7328 u46 46),(R u79 Z646 79)⟩,⟨Z1456,(R Z5063 u84 84),Z1456,Z1456⟩,⟨(R u49 Z2548 49),(R Z5739 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3233 63),Z6763,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4324,(R Z7619 u46 46),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z5188 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R Z6032 u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3412,(R Z6898 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z148,Z3679,(R Z7106 u74 74),Z148⟩,⟨Z1181,Z4551,(R Z7838 u46 46),Z1181⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),Z5431,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112)⟩,⟨(R u113 Z2953 113),(R Z6310 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3864,(R Z7228 u34 34),(R u1 Z421 1)⟩,⟨Z1355,(R (R (R Z4780 u72 72) u84 84) u112 112),Z1355,Z1355⟩,⟨Z2347,Z5587,Z2347,Z2347⟩,⟨Z3112,Z6663,Z3112,Z3112⟩⟩,⟨⟨(R Z693 u46 46),Z4172,(R (R Z7358 u34 34) u46 46),(R Z693 u46 46)⟩,⟨Z1503,Z5101,Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z5774,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3258 127),Z6815,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z917,Z4370,(R Z7651 u34 34),Z917⟩,⟨Z1813,(R Z5223 u84 84),Z1813,Z1813⟩,⟨Z2764,(R Z6106 u74 74),Z2764,Z2764⟩,⟨Z3489,Z6924,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R Z7005 u46 46),(R u65 Z24 65)⟩,⟨Z984,Z4438,(R Z7720 u94 94),Z984⟩,⟨(R u104 Z1857 104),(R (R Z5251 u84 84) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2834 127),(R Z6160 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R (R Z7135 u34 34) u74 74),(R u65 Z221 65)⟩,⟨Z1280,(R Z4664 u106 106),Z1280,Z1280⟩,⟨Z2135,(R Z5504 u112 112),Z2135,Z2135⟩,⟨Z3004,(R (R Z6496 u34 34) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z525 15),(R Z3980 u72 72),(R Z7256 u34 34),(R u15 Z525 15)⟩,⟨Z1393,(R (R Z4834 u72 72) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z5660,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3163 127),Z6725,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4208 u84 84),(R Z7444 u34 34),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5127,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2661,(R Z5859 u112 112),Z2661,Z2661⟩,⟨(R u127 Z3297 127),(R Z6845 u34 34),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7040 u74 74),(R u1 Z43 1)⟩,⟨(R u86 Z1052 86),(R Z4488 u106 106),(R Z7745 u34 34),(R u86 Z1052 86)⟩,⟨Z1912,(R (R Z5270 u84 84) u106 106),Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),Z6212,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z3773,(R Z7170 u74 74),(R u38 Z262 38)⟩,⟨Z1298,(R Z4716 u112 112),Z1298,Z1298⟩,⟨(R u108 Z2224 108),(R Z5528 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),(R (R Z6556 u34 34) u46 46),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4024 u72 72) u106 106),Z7294,(R u108 (R u76 Z610 76) 108)⟩,⟨(R u76 Z1426 76),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2534 113),Z5712,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3211,(R Z6747 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z762 15),(R Z4244 u84 84),(R Z7591 u34 34),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5155,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),Z6007,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3352,Z6882,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R Z7066 u74 74),(R u65 Z115 65)⟩,⟨Z1141,Z4536,(R Z7793 u46 46),Z1141⟩,⟨(R u104 Z2006 104),(R (R Z5308 u84 84) u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),(R Z6255 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3832,Z7199,(R Z349 u72 72)⟩,⟨Z1323,(R Z4766 u72 72),Z1323,Z1323⟩,⟨Z2327,(R Z5562 u112 112),Z2327,Z2327⟩,⟨(R Z3095 u44 44),Z6595,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4136,(R Z7332 u94 94),(R u79 Z657 79)⟩,⟨Z1471,(R Z5068 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2570 113),Z5744,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3241 63),(R Z6769 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z864,(R Z4342 u106 106),Z7631,Z864⟩,⟨Z1786,(R Z5209 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2731 113),(R Z6062 u34 34),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3420,(R Z6906 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3686,(R Z7110 u74 74),(R Z162 u12 12)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4573 u112 112),(R Z7850 u46 46),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2087,Z5442,Z2087,Z2087⟩,⟨Z2961,Z6404,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z3874,Z7235,(R u65 Z446 65)⟩,⟨Z1363,(R Z4802 u72 72),Z1363,Z1363⟩,⟨(R (R Z2397 u106 106) u112 112),Z5602,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u108 Z3117 108),(R Z6692 u46 46),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z697 u46 46),Z4180,Z7364,(R Z697 u46 46)⟩,⟨Z1510,Z5105,Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z5785 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3263 127),Z6821,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z941,Z4380,Z7675,Z941⟩,⟨Z1818,(R Z5229 u84 84),Z1818,Z1818⟩,⟨(R Z2775 u22 22),(R (R Z6130 u34 34) u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3496,(R Z6961 u34 34),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R (R Z6982 u34 34) u94 94),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z4406 u112 112),(R (R Z7688 u34 34) u94 94),(R Z964 u84 84)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),(R Z5234 u84 84),(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨(R u86 Z2792 86),(R Z6135 u74 74),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z167 u12 12),Z3704,(R (R (R Z7118 u34 34) u74 74) u94 94),(R Z167 u12 12)⟩,⟨Z1256,Z4628,Z1256,Z1256⟩,⟨Z2104,(R Z5457 u106 106),Z2104,Z2104⟩,⟨Z2978,(R Z6412 u34 34),Z2978,Z2978⟩⟩,⟨⟨(R Z455 u74 74),Z3880,(R Z7242 u94 94),(R Z455 u74 74)⟩,⟨Z1370,(R Z4810 u72 72),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5615,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3127 63),Z6707,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4194 u84 84),Z7376,(R Z721 u94 94)⟩,⟨(R Z1521 u22 22),(R Z5111 u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2633 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3268 63),Z6828,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,Z7015,(R u65 Z29 65)⟩,⟨(R Z993 u24 24),(R Z4454 u112 112),(R Z7730 u94 94),(R Z993 u24 24)⟩,⟨(R u104 Z1863 104),(R Z5256 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2847 127),Z6170,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R Z7143 u74 74),(R u65 Z233 65)⟩,⟨Z1287,(R Z4680 u112 112),Z1287,Z1287⟩,⟨Z2189,Z5510,Z2189,Z2189⟩,⟨(R Z3014 u106 106),(R Z6532 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z3994 u72 72),Z7266,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1399,(R Z4849 u72 72),Z1399,Z1399⟩,⟨(R u49 Z2518 49),Z5671,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3177,(R Z6732 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),(R Z4216 u84 84),(R Z7451 u34 34),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),Z5136,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2669,(R Z5958 u74 74),Z2669,Z2669⟩,⟨Z3319,Z6854,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3603,(R Z7045 u74 74),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4502,(R Z7757 u34 34),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z1922 u102 102),(R Z5290 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2892 88),Z6231,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z300,Z3799,Z7176,Z300⟩,⟨Z1303,Z4726,Z1303,Z1303⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5534,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u127 Z3061 127),(R Z6563 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4036 u72 72) u112 112),(R Z7303 u46 46),(R u15 Z621 15)⟩,⟨(R u76 Z1436 76),(R (R Z4899 u72 72) u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2539 113),Z5730,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3224,(R Z6753 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z787 79),(R Z4250 u84 84),Z7597,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5174 u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6022,Z2700,Z2700⟩,⟨Z3378,(R Z6889 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R (R Z7096 u74 74) u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),Z4544,Z7805,(R u88 Z1156 88)⟩,⟨Z2029,Z5419,Z2029,Z2029⟩,⟨(R u49 Z2930 49),Z6272,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3854,Z7219,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z4772 u72 72) u84 84),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2339,(R Z5573 u112 112),Z2339,Z2339⟩,⟨Z3101,Z6607,Z3101,Z3101⟩⟩,⟨⟨Z671,Z4146,(R Z7344 u94 94),Z671⟩,⟨Z1493,Z5088,Z1493,Z1493⟩,⟨(R u113 Z2575 113),Z5750,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3251 127),Z6778,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4354 u112 112),(R Z7642 u94 94),(R Z887 u22 22)⟩,⟨Z1796,(R (R Z5215 u84 84) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2744 113),Z6079,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3456,Z6916,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R Z6993 u34 34),(R u1 Z12 1)⟩,⟨Z969,Z4414,(R (R Z7694 u34 34) u94 94),Z969⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5240 u84 84) u106 106),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2806,(R Z6140 u74 74),Z2806,Z2806⟩⟩,⟨⟨Z194,Z3713,(R (R Z7125 u74 74) u94 94),Z194⟩,⟨Z1261,(R Z4636 u112 112),Z1261,Z1261⟩,⟨Z2109,(R Z5469 u112 112),Z2109,Z2109⟩,⟨Z2987,(R Z6454 u34 34),Z2987,Z2987⟩⟩,⟨⟨Z478,Z3884,(R Z7247 u94 94),Z478⟩,⟨Z1377,(R Z4815 u72 72),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3138 63),Z6714,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4198 u84 84),Z7395,(R u15 Z727 15)⟩,⟨Z1553,Z5115,Z1553,Z1553⟩,⟨Z2645,(R (R Z5849 u106 106) u112 112),Z2645,Z2645⟩,⟨(R u63 Z3272 63),(R (R Z6835 u46 46) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z7026,(R u65 Z34 65)⟩,⟨Z1037,Z4462,(R Z7735 u34 34),Z1037⟩,⟨(R u38 Z1874 38),(R (R Z5261 u84 84) u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2855,(R Z6192 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z244,Z3762,(R Z7149 u74 74),Z244⟩,⟨Z1291,(R Z4694 u112 112),Z1291,Z1291⟩,⟨(R Z2211 u44 44),Z5520,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,(R Z6538 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R Z4002 u72 72),Z7280,(R u79 Z555 79)⟩,⟨Z1407,(R Z4854 u72 72),Z1407,Z1407⟩,⟨(R u113 Z2527 113),(R Z5698 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3198 u46 46),(R (R Z6737 u74 74) u94 94),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4234 u84 84),Z7577,(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R Z5141 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2678,Z5968,Z2678,Z2678⟩,⟨Z3324,(R Z6870 u46 46),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7052 u74 74),(R u1 Z89 1)⟩,⟨(R u86 Z1112 86),Z4512,(R Z7766 u34 34),(R u86 Z1112 86)⟩,⟨(R (R (R u38 (R Z1946 u34 34) 38) u40 40) u46 46),(R (R Z5297 u84 84) u106 106),(R (R (R u38 (R Z1946 u34 34) 38) u40 40) u46 46),(R (R (R u38 (R Z1946 u34 34) 38) u40 40) u46 46)⟩,⟨(R u88 Z2900 88),Z6243,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3817,Z7180,(R u15 Z309 15)⟩,⟨Z1307,(R (R Z4751 u72 72) u84 84),Z1307,Z1307⟩,⟨Z2313,(R Z5538 u112 112),Z2313,Z2313⟩,⟨Z3071,(R Z6568 u34 34),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z633 15),(R Z4044 u72 72),(R Z7321 u94 94),(R u15 Z633 15)⟩,⟨Z1452,(R Z5060 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R Z5735 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3228 u94 94),(R Z6760 u46 46),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4318,Z7606,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1761 u102 102),(R Z5179 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2707 49),Z6027,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3395,(R Z6893 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3670,(R (R Z7103 u46 46) u74 74),Z139⟩,⟨(R u88 Z1162 88),Z4548,Z7815,(R u88 Z1162 88)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),Z5428,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u113 Z2946 113),Z6290,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z7225,(R u1 Z414 1)⟩,⟨Z1344,(R (R (R Z4777 u72 72) u84 84) u106 106),Z1344,Z1344⟩,⟨Z2343,Z5584,Z2343,Z2343⟩,⟨(R u108 Z3109 108),Z6622,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z685,(R Z4164 u106 106),(R Z7353 u34 34),Z685⟩,⟨(R Z1497 u94 94),(R Z5098 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,(R Z5764 u112 112),Z2594,Z2594⟩,⟨(R u127 Z3255 127),Z6810,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u86 Z908 86),Z4364,(R (R Z7648 u34 34) u46 46),(R u86 Z908 86)⟩,⟨Z1808,(R Z5220 u84 84),Z1808,Z1808⟩,⟨Z2755,Z6099,Z2755,Z2755⟩,⟨Z3465,(R Z6921 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z6999 u34 34),(R u65 Z21 65)⟩,⟨Z978,Z4424,(R Z7704 u94 94),Z978⟩,⟨(R u108 Z1853 108),(R Z5246 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2815 63),(R Z6157 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3721,(R (R Z7129 u34 34) u74 74),(R u1 Z201 1)⟩,⟨Z1268,(R Z4652 u106 106),Z1268,Z1268⟩,⟨(R Z2131 u106 106),(R Z5492 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2995,Z6492,Z2995,Z2995⟩⟩,⟨⟨Z484,Z3922,(R (R Z7253 u34 34) u46 46),Z484⟩,⟨Z1389,(R Z4824 u72 72),Z1389,Z1389⟩,⟨(R (R Z2477 u44 44) u46 46),Z5653,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3153 127),(R Z6720 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4202 u84 84),Z7426,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5123 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2655,(R Z5853 u112 112),Z2655,Z2655⟩,⟨(R u127 Z3292 127),(R Z6840 u34 34),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z7035,(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),Z4472,(R Z7740 u34 34),(R Z1046 u22 22)⟩,⟨Z1887,(R Z5265 u84 84),Z1887,Z1887⟩,⟨(R Z2880 u40 40),Z6200,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u38 Z256 38),Z3767,(R Z7161 u74 74),(R u38 Z256 38)⟩,⟨Z1295,Z4706,Z1295,Z1295⟩,⟨(R u108 Z2218 108),(R Z5525 u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3036 63),(R Z6548 u34 34),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4007 u72 72),Z7290,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1421,(R Z4858 u72 72),Z1421,Z1421⟩,⟨(R u113 Z2531 113),Z5709,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3203 u46 46),(R (R Z6744 u46 46) u74 74),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z758,(R (R Z4239 u84 84) u112 112),(R Z7587 u94 94),Z758⟩,⟨(R Z1655 u94 94),Z5146,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2685,(R Z5992 u34 34),Z2685,Z2685⟩,⟨Z3335,(R Z6878 u46 46),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R Z7059 u74 74),(R u1 Z101 1)⟩,⟨(R u86 Z1121 86),(R Z4528 u106 106),Z7785,(R u86 Z1121 86)⟩,⟨(R Z2001 u40 40),(R Z5304 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6250 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,Z7186,(R u79 Z343 79)⟩,⟨Z1314,(R Z4757 u72 72),Z1314,Z1314⟩,⟨(R Z2319 u46 46),(R Z5547 u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3092 u44 44),(R Z6587 u46 46),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4124 u84 84),Z7329,(R u79 Z647 79)⟩,⟨Z1464,(R Z5065 u84 84),Z1464,Z1464⟩,⟨(R u49 Z2550 49),Z5740,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3234 63),Z6764,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4326,Z7620,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1770,(R Z5189 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2718 49),Z6035,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3415,(R Z6899 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z153,Z3680,(R (R Z7107 u74 74) u94 94),Z153⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4552,Z7840,(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2083,(R Z5436 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z6311 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3866,Z7229,(R u1 Z423 1)⟩,⟨Z1356,(R (R Z4781 u72 72) u84 84),Z1356,Z1356⟩,⟨Z2384,Z5596,Z2384,Z2384⟩,⟨(R u108 Z3113 108),Z6666,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4174 u112 112),(R Z7359 u34 34),(R Z694 u46 46)⟩,⟨Z1504,Z5102,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z5775 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3259 127),Z6817,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z922,Z4372,Z7654,Z922⟩,⟨Z1814,(R Z5224 u84 84),Z1814,Z1814⟩,⟨(R u38 Z2765 38),(R Z6120 u74 74),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3491,Z6929,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,Z7006,(R u65 Z25 65)⟩,⟨Z985,Z4440,(R Z7721 u94 94),Z985⟩,⟨(R u108 Z1858 108),(R Z5252 u84 84),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2837 127),(R Z6161 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R (R Z7136 u34 34) u74 74),(R u65 Z225 65)⟩,⟨Z1282,(R Z4668 u106 106),Z1282,Z1282⟩,⟨Z2146,(R Z5505 u112 112),Z2146,Z2146⟩,⟨Z3006,(R Z6500 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z3982 u72 72) u84 84),Z7259,(R u15 Z529 15)⟩,⟨Z1394,(R Z4836 u72 72),Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z5661,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3164 127),(R Z6727 u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4209 u84 84),(R Z7445 u34 34),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5128,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,(R Z5869 u112 112),Z2664,Z2664⟩,⟨(R u127 Z3299 127),(R Z6846 u34 34),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z7041 u74 74),(R u65 Z62 65)⟩,⟨(R u86 Z1053 86),Z4492,(R Z7746 u34 34),(R u86 Z1053 86)⟩,⟨Z1913,(R (R Z5273 u84 84) u112 112),Z1913,Z1913⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6219 u46 46),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3774,(R Z7171 u74 74),(R Z268 u22 22)⟩,⟨Z1299,(R Z4718 u112 112),Z1299,Z1299⟩,⟨Z2241,Z5529,Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R Z6558 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4028 u72 72),Z7295,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1427,(R (R Z4886 u72 72) u106 106),Z1427,Z1427⟩,⟨(R u113 Z2535 113),(R Z5713 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3214,Z6748,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z766 15),(R Z4245 u84 84),(R (R Z7593 u34 34) u46 46),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u84 84),Z6008,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3355,Z6883,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R (R Z7072 u34 34) u74 74),(R u65 Z116 65)⟩,⟨Z1142,(R Z4537 u112 112),Z7794,Z1142⟩,⟨(R u104 Z2007 104),(R (R Z5309 u84 84) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),(R Z6256 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,Z3842,Z7215,Z354⟩,⟨Z1329,(R Z4767 u72 72),Z1329,Z1329⟩,⟨Z2329,Z5564,Z2329,Z2329⟩,⟨(R Z3096 u44 44),Z6596,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4138,(R Z7333 u34 34),(R u79 Z658 79)⟩,⟨Z1473,(R (R Z5069 u84 84) u112 112),Z1473,Z1473⟩,⟨(R u113 Z2571 113),Z5745,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3247 63),Z6770,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z878,(R Z4344 u106 106),Z7632,Z878⟩,⟨Z1787,(R Z5210 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2732 113),(R Z6063 u34 34),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3428,(R Z6907 u34 34),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3688,(R Z7112 u74 74),(R Z163 u12 12)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R Z4575 u112 112),(R Z7851 u46 46),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2089,Z5443,Z2089,Z2089⟩,⟨Z2965,(R Z6408 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z3875,Z7236,(R u65 Z447 65)⟩,⟨Z1364,(R Z4803 u72 72),Z1364,Z1364⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5604 u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3119,(R Z6700 u46 46),Z3119,Z3119⟩⟩,⟨⟨Z706,Z4184,Z7368,Z706⟩,⟨Z1512,Z5107,Z1512,Z1512⟩,⟨(R u113 Z2622 113),Z5788,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3264,Z6823,Z3264,Z3264⟩⟩,⟨⟨Z960,Z4384,(R Z7682 u46 46),Z960⟩,⟨Z1828,(R Z5230 u84 84),Z1828,Z1828⟩,⟨Z2781,(R (R Z6131 u34 34) u74 74),Z2781,Z2781⟩,⟨Z3498,Z6970,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33544 ok33544)
